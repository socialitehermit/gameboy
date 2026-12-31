#!/usr/bin/env node
/**
 * Execute ALL Lean-emitted 32 KB .gb clear-signer ROMs LIVE on unmodified Agave 4.5.0
 * inside emulator/build/gameboy.so, driving each case's full multi-frame joypad script
 * from build/tx_fixtures.json. Verifies 0/23,040 pixel diffs vs the reference LR35902
 * vectors in build/ref_vectors.json and exact WRAM state on every frame.
 * Env: RPC_URL (default http://127.0.0.1:18899), PAYER_PATH (required funded keypair JSON).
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
const SOLANA_BIN = process.env.SOLANA_BIN || `${process.env.HOME}/.local/share/solana/install/active_release/bin/solana`;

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
const WRAM_BYTES = 96; // covers status..flags incl. curPage/maxViewed/hasDanger/altBadge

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
    wram: buf.subarray(OFF_WRAM, OFF_WRAM + WRAM_BYTES),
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
  if (!ref) throw new Error(`No reference vectors for case ${c.name}`);
  const rom = new Uint8Array(fs.readFileSync(`${BUILD}/${c.romFile}`));
  await uploadRom(progAddr, romAcct.address, rom);

  const initRes = await sendTx([initIx(progAddr, romAcct.address, stateAcct.address)], { cuLimit: 50_000 });
  const initCu = extractProgCU(initRes.logs, progAddr);

  const frames = ref.frames;
  if (!Array.isArray(frames) || frames.length === 0) throw new Error(`${c.name}: missing reference frames`);

  const outFrames = [];
  let prevStatus = null;
  for (let fi = 0; fi < frames.length; fi++) {
    const rf = frames[fi];
    const joy = rf.joy;
    const cuLimit = fi === 0 ? 1_100_000 : 400_000;
    const res = await sendTx([stepFrameIx(progAddr, romAcct.address, stateAcct.address, joy, 25000, 1)], { cuLimit });
    const cu = extractProgCU(res.logs, progAddr);
    const st = await readState(stateAcct.address);
    const expFb = Buffer.from(rf.fbHex, 'hex');
    const expWram = Buffer.from(rf.wramHex, 'hex');
    const pxDiffs = countPixelDiffs(st.fb, expFb);
    const wramMatch = st.wram.toString('hex') === expWram.toString('hex');
    const status = st.wram[0];

    if (pxDiffs !== 0 || !wramMatch || status !== rf.status) {
      throw new Error(`${c.name} frame ${fi} MISMATCH: pxDiffs=${pxDiffs}/${FB_PIXELS} wramMatch=${wramMatch} status=0x${status.toString(16)} expected=0x${rf.status.toString(16)}`);
    }

    outFrames.push({
      joy,
      cu,
      insns: st.lastInsns,
      status,
      pxDiffs,
      wramHex: st.wram.toString('hex'),
      fbHex: st.fb.toString('hex'),
    });
    prevStatus = status;
  }

  const last = outFrames[outFrames.length - 1];
  dump.cases[c.name] = {
    romFile: c.romFile,
    action: c.action,
    initCu,
    frames: outFrames,
    // Back-compat flat fields for the showcase renderer (F0 + final frame).
    f0Cu: outFrames[0].cu,
    f0Insns: outFrames[0].insns,
    f0Status: outFrames[0].status,
    f0WramHex: outFrames[0].wramHex,
    f0FbHex: outFrames[0].fbHex,
    f1Cu: last.cu,
    f1Insns: last.insns,
    f1Status: last.status,
    f1WramHex: last.wramHex,
    f1FbHex: last.fbHex,
  };

  console.log(
    `  [PASS] ${c.romFile.padEnd(32)} | Init=${String(initCu).padStart(4)} CU | ${outFrames.length} frames | ` +
    `F0=${outFrames[0].cu.toLocaleString().padStart(7)} CU | final st=0x${last.status.toString(16)} | 0/${FB_PIXELS} px diffs every frame`
  );
}

fs.writeFileSync(`${BUILD}/agave_frames.json`, JSON.stringify(dump, null, 2));
console.log(`\nALL ${meta.cases.length} LEAN-GB SIGNER ROMS VERIFIED LIVE ON AGAVE 4.5.0!`);
