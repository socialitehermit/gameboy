#!/usr/bin/env node
/**
 * Execute all 4 Lean-emitted 32 KB .gb clear-signer ROMs LIVE on unmodified Agave 4.5.0
 * inside emulator/build/gameboy.so.
 * Verifies 0 pixel diffs vs reference LR35902 emulator, exact WRAM state, and CU budgets.
 */
import {
  createSolanaRpc, createKeyPairSignerFromBytes, generateKeyPairSigner, pipe,
  createTransactionMessage, setTransactionMessageFeePayerSigner,
  setTransactionMessageLifetimeUsingBlockhash, appendTransactionMessageInstructions,
  setTransactionMessageConfig, getBase64EncodedWireTransaction,
  signTransactionMessageWithSigners, address, getAddressEncoder, AccountRole,
} from '@solana/kit';
import { execFileSync } from 'child_process';
import fs from 'fs';

const RPC_URL = process.env.RPC_URL || 'http://127.0.0.1:18899';
const rpc = createSolanaRpc(RPC_URL);
const PAYER_PATH = process.env.PAYER_PATH;
if (!PAYER_PATH) throw new Error('Set PAYER_PATH to a funded test keypair JSON');
const payerBytes = new Uint8Array(JSON.parse(fs.readFileSync(PAYER_PATH, 'utf8')));
const payer = await createKeyPairSignerFromBytes(payerBytes);
const addrEnc = getAddressEncoder();
const SYSTEM = address('11111111111111111111111111111111');
const SOLANA_BIN = `${process.env.HOME}/.local/share/solana/install/active_release/bin/solana`;

const ROOT = new URL('.', import.meta.url).pathname;
const SO_PATH = `${ROOT}emulator/build/gameboy.so`;
const BUILD = `${ROOT}build`;

const ROM_SIZE = 32768;
const STATE_SIZE = 22560;
const OFF_LAST_INSNS = 72;
const OFF_WRAM = 8320;
const OFF_FB = 16800;
const FB_SIZE = 5760;
const FB_PIXELS = 23040;

const IX_INIT = 0;
const IX_WRITE_ROM_CHUNK = 1;
const IX_STEP_FRAME = 2;

const safeJson = (v) => JSON.stringify(v, (_, x) => (typeof x === 'bigint' ? x.toString() : x));
function concat(...parts) {
  const len = parts.reduce((a, b) => a + b.length, 0);
  const out = new Uint8Array(len);
  let o = 0;
  for (const p of parts) { out.set(p, o); o += p.length; }
  return out;
}
function u64le(n) { const b = new Uint8Array(8); new DataView(b.buffer).setBigUint64(0, BigInt(n), true); return b; }
function u32le(n) { const b = new Uint8Array(4); new DataView(b.buffer).setUint32(0, n >>> 0, true); return b; }
function u16le(n) { const b = new Uint8Array(2); new DataView(b.buffer).setUint16(0, n & 0xffff, true); return b; }

function createAccountIx(payerSigner, newAcctSigner, lamports, space, ownerAddr) {
  return {
    programAddress: SYSTEM,
    accounts: [
      { address: payerSigner.address, role: AccountRole.WRITABLE_SIGNER, signer: payerSigner },
      { address: newAcctSigner.address, role: AccountRole.WRITABLE_SIGNER, signer: newAcctSigner },
    ],
    data: concat(u32le(0), u64le(lamports), u64le(space), addrEnc.encode(ownerAddr)),
  };
}
function writeRomChunkIx(progAddr, romAddr, offset, bytes) {
  return {
    programAddress: progAddr,
    accounts: [{ address: romAddr, role: AccountRole.WRITABLE }],
    data: concat(new Uint8Array([IX_WRITE_ROM_CHUNK]), u32le(offset), bytes),
  };
}
function initIx(progAddr, romAddr, stateAddr) {
  return {
    programAddress: progAddr,
    accounts: [
      { address: romAddr, role: AccountRole.READONLY },
      { address: stateAddr, role: AccountRole.WRITABLE },
    ],
    data: new Uint8Array([IX_INIT]),
  };
}
function stepFrameIx(progAddr, romAddr, stateAddr, joypadMask, maxInsns = 25000, renderPpu = 1) {
  return {
    programAddress: progAddr,
    accounts: [
      { address: romAddr, role: AccountRole.READONLY },
      { address: stateAddr, role: AccountRole.WRITABLE },
    ],
    data: concat(new Uint8Array([IX_STEP_FRAME, joypadMask & 0xff]), u16le(maxInsns), new Uint8Array([renderPpu & 0xff])),
  };
}

async function sendTx(instructions, { cuLimit = 300_000 } = {}) {
  const { value: bh } = await rpc.getLatestBlockhash().send();
  const msg = pipe(
    createTransactionMessage({ version: 1 }),
    m => setTransactionMessageFeePayerSigner(payer, m),
    m => setTransactionMessageLifetimeUsingBlockhash(bh, m),
    m => setTransactionMessageConfig({ computeUnitLimit: cuLimit, loadedAccountsDataSizeLimit: 64 * 1024 * 1024 }, m),
    m => appendTransactionMessageInstructions(instructions, m),
  );
  const signed = await signTransactionMessageWithSigners(msg);
  const b64 = getBase64EncodedWireTransaction(signed);
  const sig = await rpc.sendTransaction(b64, { encoding: 'base64', skipPreflight: false }).send();
  for (let i = 0; i < 60; i++) {
    const st = await rpc.getSignatureStatuses([sig]).send();
    if (st.value[0]?.confirmationStatus) {
      const tx = await rpc.getTransaction(sig, { encoding: 'json', maxSupportedTransactionVersion: 1 }).send();
      const logs = tx?.meta?.logMessages || [];
      if (st.value[0].err) throw new Error(`tx failed: ${safeJson(st.value[0].err)}\n${logs.join('\n')}`);
      return { sig, logs };
    }
    await new Promise(r => setTimeout(r, 80));
  }
  throw new Error('timeout confirming ' + sig);
}

function extractProgCU(logs, progAddr) {
  const matches = [];
  for (const l of logs) {
    const m = l.match(new RegExp(`Program ${progAddr} consumed (\\d+) of`));
    if (m) matches.push(parseInt(m[1], 10));
  }
  return matches.length ? matches[matches.length - 1] : -1;
}

async function uploadRom(progAddr, romAddr, romBytes) {
  const chunkSize = 3200;
  for (let off = 0; off < romBytes.length; off += chunkSize) {
    const slice = romBytes.subarray(off, Math.min(romBytes.length, off + chunkSize));
    await sendTx([writeRomChunkIx(progAddr, romAddr, off, slice)], { cuLimit: 50_000 });
  }
}

async function readState(stateAddr) {
  const acct = await rpc.getAccountInfo(stateAddr, { encoding: 'base64' }).send();
  const buf = Buffer.from(acct.value.data[0], 'base64');
  return {
    lastInsns: buf.readUInt32LE(OFF_LAST_INSNS),
    wram: buf.subarray(OFF_WRAM, OFF_WRAM + 32),
    fb: buf.subarray(OFF_FB, OFF_FB + FB_SIZE),
  };
}

function countPixelDiffs(fbA, fbB) {
  let diffs = 0;
  for (let i = 0; i < FB_SIZE; i++) {
    const x = fbA[i] ^ fbB[i];
    if (x === 0) continue;
    if (x & 0xc0) diffs++;
    if (x & 0x30) diffs++;
    if (x & 0x0c) diffs++;
    if (x & 0x03) diffs++;
  }
  return diffs;
}

const meta = JSON.parse(fs.readFileSync(`${BUILD}/tx_fixtures.json`, 'utf8'));
const refVec = JSON.parse(fs.readFileSync(`${BUILD}/ref_vectors.json`, 'utf8'));

// Deploy gameboy.so
const soBytes = fs.statSync(SO_PATH).size;
const deployOut = execFileSync(SOLANA_BIN, [
  'program', 'deploy', SO_PATH,
  '--generate-ephemeral-program-id',
  '--url', RPC_URL,
  '--keypair', PAYER_PATH,
  '--output', 'json',
], { encoding: 'utf8' });
const progAddr = address(JSON.parse(deployOut).programId);
await new Promise(r => setTimeout(r, 600));

const romAcct = await generateKeyPairSigner();
const stateAcct = await generateKeyPairSigner();
const romRent = await rpc.getMinimumBalanceForRentExemption(BigInt(ROM_SIZE)).send();
const stateRent = await rpc.getMinimumBalanceForRentExemption(BigInt(STATE_SIZE)).send();
await sendTx([
  createAccountIx(payer, romAcct, romRent, ROM_SIZE, progAddr),
  createAccountIx(payer, stateAcct, stateRent, STATE_SIZE, progAddr),
], { cuLimit: 100_000 });

console.log(`\n=== LIVE AGAVE 4.5.0: LEAN-GB SIGNER ===`);
console.log(`  Program  : ${progAddr} (${soBytes.toLocaleString()} B sBPFv3 ELF)`);
console.log(`  RomAcct  : ${romAcct.address}`);
console.log(`  StateAcct: ${stateAcct.address}\n`);

const dump = {
  programId: String(progAddr),
  elfBytes: soBytes,
  cases: {},
};

for (const c of meta.cases) {
  const ref = refVec.cases[c.name];
  const rom = new Uint8Array(fs.readFileSync(`${BUILD}/${c.romFile}`));
  await uploadRom(progAddr, romAcct.address, rom);

  const initRes = await sendTx([initIx(progAddr, romAcct.address, stateAcct.address)], { cuLimit: 50_000 });
  const initCu = extractProgCU(initRes.logs, progAddr);

  // Frame 0: parse + render full clear-signing screen in ONE Solana tx
  const f0Res = await sendTx([stepFrameIx(progAddr, romAcct.address, stateAcct.address, 0, 25000, 1)], { cuLimit: 1_100_000 });
  const f0Cu = extractProgCU(f0Res.logs, progAddr);
  const st0 = await readState(stateAcct.address);
  const f0Diffs = countPixelDiffs(st0.fb, Buffer.from(ref.f0FbHex, 'hex'));
  const f0WramMatch = st0.wram.toString('hex') === ref.f0WramHex;

  // Frame 1: apply joypad button (BTN_A / BTN_B)
  const f1Res = await sendTx([stepFrameIx(progAddr, romAcct.address, stateAcct.address, ref.joy1, 25000, 1)], { cuLimit: 400_000 });
  const f1Cu = extractProgCU(f1Res.logs, progAddr);
  const st1 = await readState(stateAcct.address);
  const f1Diffs = countPixelDiffs(st1.fb, Buffer.from(ref.f1FbHex, 'hex'));
  const f1WramMatch = st1.wram.toString('hex') === ref.f1WramHex;

  if (f0Diffs !== 0 || f1Diffs !== 0 || !f0WramMatch || !f1WramMatch) {
    throw new Error(`${c.name} MISMATCH: f0Diffs=${f0Diffs} f1Diffs=${f1Diffs} wram0=${f0WramMatch} wram1=${f1WramMatch}`);
  }

  dump.cases[c.name] = {
    romFile: c.romFile,
    initCu,
    f0Cu,
    f1Cu,
    f0Insns: st0.lastInsns,
    f1Insns: st1.lastInsns,
    f0Diffs,
    f1Diffs,
    f0Status: st0.wram[0],
    f1Status: st1.wram[0],
    joy1: ref.joy1,
    f0WramHex: st0.wram.toString('hex'),
    f1WramHex: st1.wram.toString('hex'),
    f0FbHex: st0.fb.toString('hex'),
    f1FbHex: st1.fb.toString('hex'),
  };

  console.log(
    `  [PASS] ${c.romFile.padEnd(25)} | Init=${String(initCu).padStart(4)} CU | F0=${f0Cu.toLocaleString().padStart(7)} CU (${st0.lastInsns} insns, ${f0Diffs}/${FB_PIXELS} px) | F1=${f1Cu.toLocaleString().padStart(7)} CU (joy=0x${ref.joy1.toString(16)}, st=0x${st0.wram[0].toString(16)}->0x${st1.wram[0].toString(16)}, ${f1Diffs}/${FB_PIXELS} px)`
  );
}

fs.writeFileSync(`${BUILD}/agave_frames.json`, JSON.stringify(dump, null, 2));
console.log(`\nALL 4 LEAN-GB SIGNER ROMS VERIFIED LIVE ON AGAVE 4.5.0!`);
