#!/usr/bin/env node
/**
 * Live Agave 4.5.0 deployment, verification & benchmark of `sbpf-gameboy` —
 * a real Nintendo Game Boy (Sharp LR35902 CPU + 160x144 2bpp Tile/Window/OAM PPU)
 * emulator in hand-tuned sBPFv3 executing genuine `.gb` ROMs natively on Solana L1!
 */
import {
  createSolanaRpc, createKeyPairSignerFromBytes, generateKeyPairSigner, pipe,
  createTransactionMessage, setTransactionMessageFeePayerSigner,
  setTransactionMessageLifetimeUsingBlockhash, appendTransactionMessageInstructions,
  setTransactionMessageConfig, getBase64EncodedWireTransaction,
  signTransactionMessageWithSigners, address, getAddressEncoder, AccountRole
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

const ROOT = new URL('.', import.meta.url).pathname.replace(/\/$/, '');
const BUILD = `${ROOT}/build`;
const SO_PATH = `${BUILD}/gameboy.so`;

const ROM_SIZE = 32768;
const STATE_SIZE = 22560;
const OFF_PC = 18;
const OFF_FRAME_COUNT = 48;
const OFF_TOTAL_INSNS = 56;
const OFF_LAST_INSNS = 72;
const OFF_LAST_HALT_FF = 76;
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

async function sendTx(instructions, { cuLimit = 300_000, expectFail = false } = {}) {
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
  if (expectFail) {
    const sim = await rpc.simulateTransaction(b64, { encoding: 'base64', sigVerify: false }).send();
    return { err: sim.value.err, logs: sim.value.logs };
  }
  const sig = await rpc.sendTransaction(b64, { encoding: 'base64', skipPreflight: false }).send();
  for (let i = 0; i < 60; i++) {
    const st = await rpc.getSignatureStatuses([sig]).send();
    if (st.value[0]?.confirmationStatus) {
      const tx = await rpc.getTransaction(sig, { encoding: 'json', maxSupportedTransactionVersion: 1 }).send();
      const logs = tx?.meta?.logMessages || [];
      const units = Number(tx?.meta?.computeUnitsConsumed || 0);
      if (st.value[0].err) throw new Error(`tx failed: ${safeJson(st.value[0].err)}\n${logs.join('\n')}`);
      return { sig, logs, units };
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
  // Pack up to 3,200 B per v1 tx (4,096 B wire limit) -> 11 txs for full 32 KB .gb ROM!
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
    pc: buf.readUInt16LE(OFF_PC),
    frameCount: Number(buf.readBigUInt64LE(OFF_FRAME_COUNT)),
    totalInsns: Number(buf.readBigUInt64LE(OFF_TOTAL_INSNS)),
    lastInsns: buf.readUInt32LE(OFF_LAST_INSNS),
    lastHaltFf: buf[OFF_LAST_HALT_FF],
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

// 1. Load reference verification vectors
const refVec = JSON.parse(fs.readFileSync(`${BUILD}/ref_vectors.json`, 'utf8'));

// 2. Deploy gameboy.so to Agave 4.5.0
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

// 3. Create RomAcct (32,768 B) + StateAcct (22,560 B)
const romAcct = await generateKeyPairSigner();
const stateAcct = await generateKeyPairSigner();
const romRent = await rpc.getMinimumBalanceForRentExemption(BigInt(ROM_SIZE)).send();
const stateRent = await rpc.getMinimumBalanceForRentExemption(BigInt(STATE_SIZE)).send();
await sendTx([
  createAccountIx(payer, romAcct, romRent, ROM_SIZE, progAddr),
  createAccountIx(payer, stateAcct, stateRent, STATE_SIZE, progAddr),
], { cuLimit: 100_000 });

console.log(`\n=== LIVE AGAVE 4.5.0: sbpf-gameboy (Sharp LR35902 CPU + 160x144 2bpp DMG PPU) ===`);
console.log(`  Program  : ${progAddr} (${soBytes.toLocaleString()} B sBPFv3 ELF)`);
console.log(`  RomAcct  : ${romAcct.address} (${ROM_SIZE.toLocaleString()} B MBC0 .gb cartridge)`);
console.log(`  StateAcct: ${stateAcct.address} (${STATE_SIZE.toLocaleString()} B = 128B hdr + VRAM + WRAM + OAM + HRAM + 5,760B FB)\n`);

const dump = {
  programId: String(progAddr),
  elfBytes: soBytes,
  isa: null,
  invaders: [],
  adversarial: [],
};

// 4. Test 1: gb_isa_test.gb (31 on-ROM ISA/DAA/CB/DMA/VBlank asserts + 160x144 LCD)
{
  const rom = new Uint8Array(fs.readFileSync(`${BUILD}/gb_isa_test.gb`));
  await uploadRom(progAddr, romAcct.address, rom);
  const initRes = await sendTx([initIx(progAddr, romAcct.address, stateAcct.address)], { cuLimit: 50_000 });
  const initCu = extractProgCU(initRes.logs, progAddr);
  const stepRes = await sendTx([stepFrameIx(progAddr, romAcct.address, stateAcct.address, 0, 20000, 1)], { cuLimit: 400_000 });
  const stepCu = extractProgCU(stepRes.logs, progAddr);
  const st = await readState(stateAcct.address);
  const expFb = Buffer.from(refVec.isa_fb_hex, 'hex');
  const pxDiffs = countPixelDiffs(st.fb, expFb);
  if (st.wram[0] !== 0xca || st.wram[1] !== 0xfe || st.wram[3] !== 0x77 || pxDiffs !== 0) {
    throw new Error(`gb_isa_test failed! wram=${st.wram.subarray(0, 4).toString('hex')} pxDiffs=${pxDiffs}`);
  }
  dump.isa = {
    initCu,
    stepCu,
    insns: st.lastInsns,
    pxDiffs,
    fbHex: st.fb.toString('hex'),
  };
  console.log(`  [PASS] gb_isa_test.gb  | Init=${initCu} CU | Step+PPU=${stepCu.toLocaleString()} CU | insns=${st.lastInsns.toLocaleString()} | pxDiffs=${pxDiffs}/${FB_PIXELS}`);
}

// 5. Test 2: Hot-swap RomAcct -> gb_invaders.gb + run 12 live interactive gameplay frames!
{
  const rom = new Uint8Array(fs.readFileSync(`${BUILD}/gb_invaders.gb`));
  await uploadRom(progAddr, romAcct.address, rom);
  const initRes = await sendTx([initIx(progAddr, romAcct.address, stateAcct.address)], { cuLimit: 50_000 });
  const initCu = extractProgCU(initRes.logs, progAddr);
  console.log(`\n  [PASS] gb_invaders.gb  | Hot-swapped 32 KB .gb ROM | Init=${initCu} CU`);

  for (let fi = 0; fi < refVec.invaders_script.length; fi++) {
    const joy = refVec.invaders_script[fi];
    const cuLimit = fi === 0 ? 900_000 : 200_000;
    const res = await sendTx([stepFrameIx(progAddr, romAcct.address, stateAcct.address, joy, 25000, 1)], { cuLimit });
    const cu = extractProgCU(res.logs, progAddr);
    const st = await readState(stateAcct.address);
    const expFb = Buffer.from(refVec.invaders_frames_hex[fi], 'hex');
    const pxDiffs = countPixelDiffs(st.fb, expFb);
    const kills = st.wram[0x13];
    const score = st.wram[0x0d] * 1000 + st.wram[0x0e] * 100 + st.wram[0x0f] * 10;
    if (pxDiffs !== 0 || kills !== refVec.invaders_frame_kills[fi] || score !== refVec.invaders_frame_scores[fi]) {
      throw new Error(`Invaders frame ${fi} mismatch: pxDiffs=${pxDiffs} kills=${kills} score=${score}`);
    }
    dump.invaders.push({ frame: fi, joy, cu, insns: st.lastInsns, kills, score, pxDiffs, fbHex: st.fb.toString('hex') });
    console.log(`    Frame ${String(fi).padStart(2, ' ')} | joy=0x${joy.toString(16).padStart(2, '0')} | ${cu.toLocaleString().padStart(7, ' ')} CU | insns=${String(st.lastInsns).padStart(5, ' ')} | kills=${kills} score=${String(score).padStart(4, '0')} | pxDiffs=${pxDiffs}/${FB_PIXELS}`);
  }
}

// 6. Adversarial negative fault suite via simulateTransaction
{
  const freshState = await generateKeyPairSigner();
  await sendTx([createAccountIx(payer, freshState, stateRent, STATE_SIZE, progAddr)], { cuLimit: 50_000 });

  const faults = [
    {
      name: 'uninitialized_state',
      ixs: [stepFrameIx(progAddr, romAcct.address, freshState.address, 0, 100, 1)],
    },
    {
      name: 'oob_write_rom_chunk',
      ixs: [writeRomChunkIx(progAddr, romAcct.address, ROM_SIZE - 4, new Uint8Array(8))],
    },
    {
      name: 'bad_rom_checksum',
      ixs: [
        writeRomChunkIx(progAddr, romAcct.address, 0x014d, new Uint8Array([0x00])),
        initIx(progAddr, romAcct.address, freshState.address),
      ],
    },
    {
      name: 'bad_nintendo_logo',
      ixs: [
        writeRomChunkIx(progAddr, romAcct.address, 0x0104, new Uint8Array([0x00])),
        initIx(progAddr, romAcct.address, freshState.address),
      ],
    },
    {
      name: 'illegal_lr35902_0xD3',
      ixs: [
        writeRomChunkIx(progAddr, romAcct.address, 0x0150, new Uint8Array([0xd3])),
        initIx(progAddr, romAcct.address, freshState.address),
        stepFrameIx(progAddr, romAcct.address, freshState.address, 0, 100, 0),
      ],
    },
  ];

  let rejected = 0;
  for (const f of faults) {
    const sim = await sendTx(f.ixs, { cuLimit: 100_000, expectFail: true });
    if (!sim.err) throw new Error(`Adversarial test ${f.name} unexpectedly passed!`);
    rejected++;
    dump.adversarial.push({ name: f.name, err: safeJson(sim.err) });
  }
  console.log(`\n  [PASS] Adversarial suite | ${rejected}/${faults.length} REJECTED on-chain!`);
}

const outJson = `${BUILD}/agave_frames.json`;
fs.writeFileSync(outJson, JSON.stringify(dump, null, 2));
console.log(`  Dumped live Agave frames & telemetry: ${outJson}`);
console.log('\nALL LIVE AGAVE 4.5.0 sbpf-gameboy TESTS PASSED!');
