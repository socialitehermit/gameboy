#!/usr/bin/env node
/**
 * Execute ALL 7 Lean-emitted 32 KB .gb clear-signer + Ed25519 signing ROMs LIVE on
 * unmodified Agave 4.5.0 inside emulator/build/gameboy.so (20,512 B sBPFv3 ELF).
 *
 * For every approved ROM (`v2_pq`, `legacy_multi_danger`, `v0_alt`), runs the FULL
 * clean-room 8-bit LR35902 SHA-512 + Ed25519 signing computation live on-chain via
 * pipelined StepFrame(render_ppu=0) transactions, reads the 64-byte signature directly
 * out of on-chain StateAcct WRAM (0xC100..0xC13F), verifies it with Node's native
 * OpenSSL crypto.verify('ed25519'), and asserts 0/23,040 pixel diffs vs ref_vectors.json!
 *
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
import crypto from 'crypto';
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
const OFF_TOTAL_INSNS = 56;
const OFF_LAST_INSNS = 72;
const OFF_WRAM = 8320;
const OFF_SIG = OFF_WRAM + 0x100; // 0xC100..0xC13F (64 B Ed25519 signature)
const OFF_FB = 16800;
const FB_SIZE = 5760;
const FB_PIXELS = 23040;
const WRAM_BYTES = 96;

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

function verifyEd25519(pubHex, msgHex, sigBuf) {
  const pub = Buffer.from(pubHex, 'hex');
  const msg = Buffer.from(msgHex, 'hex');
  const spkiPrefix = Buffer.from('302a300506032b6570032100', 'hex');
  const key = crypto.createPublicKey({ key: Buffer.concat([spkiPrefix, pub]), format: 'der', type: 'spki' });
  return crypto.verify(null, msg, key, sigBuf);
}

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
function writeRomChunkIx(progAddr, romSigner, offset, bytes) {
  return {
    programAddress: progAddr,
    accounts: [{ address: romSigner.address, role: AccountRole.WRITABLE_SIGNER, signer: romSigner }],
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

async function sendTx(instructions, { cuLimit = 300_000, getLogs = true } = {}) {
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
  const sig = await rpc.sendTransaction(b64, { encoding: 'base64', skipPreflight: !getLogs }).send();
  for (let i = 0; i < 90; i++) {
    const st = await rpc.getSignatureStatuses([sig]).send();
    if (st.value[0]?.confirmationStatus) {
      if (st.value[0].err) {
        const tx = await rpc.getTransaction(sig, { encoding: 'json', maxSupportedTransactionVersion: 1 }).send();
        throw new Error(`tx failed: ${safeJson(st.value[0].err)}\n${(tx?.meta?.logMessages || []).join('\n')}`);
      }
      if (!getLogs) return { sig, logs: [] };
      const tx = await rpc.getTransaction(sig, { encoding: 'json', maxSupportedTransactionVersion: 1 }).send();
      return { sig, logs: tx?.meta?.logMessages || [] };
    }
    await new Promise(r => setTimeout(r, 60));
  }
  throw new Error('timeout confirming ' + sig);
}

/** Pipeline a batch of sequential 2-ix StepFrame(render_ppu=0) transactions for fast on-chain Ed25519 signing. */
async function sendSigningBatch(progAddr, romAddr, stateAddr, batchSize, startNonce, perIx = 43000) {
  const { value: bh } = await rpc.getLatestBlockhash().send();
  const signedB64s = await Promise.all(Array.from({ length: batchSize }, async (_, i) => {
    const ix0Insns = perIx + ((startNonce + i) & 0xff);
    const ix0 = stepFrameIx(progAddr, romAddr, stateAddr, 0, ix0Insns, 0);
    const ix1 = stepFrameIx(progAddr, romAddr, stateAddr, 0, perIx, 0);
    const msg = pipe(
      createTransactionMessage({ version: 1 }),
      m => setTransactionMessageFeePayerSigner(payer, m),
      m => setTransactionMessageLifetimeUsingBlockhash(bh, m),
      m => setTransactionMessageConfig({ computeUnitLimit: 1_400_000, loadedAccountsDataSizeLimit: 64 * 1024 * 1024 }, m),
      m => appendTransactionMessageInstructions([ix0, ix1], m),
    );
    const signed = await signTransactionMessageWithSigners(msg);
    return getBase64EncodedWireTransaction(signed);
  }));
  const sigs = await Promise.all(
    signedB64s.map((b64) => rpc.sendTransaction(b64, { encoding: 'base64', skipPreflight: true }).send()),
  );
  // Wait for all signatures in this batch to reach processed/confirmed
  for (let poll = 0; poll < 150; poll++) {
    const st = await rpc.getSignatureStatuses(sigs).send();
    let allDone = true;
    for (let j = 0; j < sigs.length; j++) {
      const v = st.value[j];
      if (!v || !v.confirmationStatus) { allDone = false; break; }
      if (v.err) {
        const tx = await rpc.getTransaction(sigs[j], { encoding: 'json', maxSupportedTransactionVersion: 1 }).send();
        throw new Error(`signing batch tx ${j} failed: ${safeJson(v.err)}\n${(tx?.meta?.logMessages || []).join('\n')}`);
      }
    }
    if (allDone) return sigs.length;
    await new Promise(r => setTimeout(r, 50));
  }
  throw new Error('timeout confirming signing batch');
}

function extractProgCU(logs, progAddr) {
  const matches = [];
  for (const l of logs) {
    const m = l.match(new RegExp(`Program ${progAddr} consumed (\\d+) of`));
    if (m) matches.push(parseInt(m[1], 10));
  }
  return matches.length ? matches[matches.length - 1] : -1;
}

async function uploadRom(progAddr, romSigner, romBytes) {
  const chunkSize = 3200;
  for (let off = 0; off < romBytes.length; off += chunkSize) {
    const slice = romBytes.subarray(off, Math.min(romBytes.length, off + chunkSize));
    await sendTx([writeRomChunkIx(progAddr, romSigner, off, slice)], { cuLimit: 50_000, getLogs: false });
  }
}

async function readState(stateAddr) {
  const acct = await rpc.getAccountInfo(stateAddr, { encoding: 'base64' }).send();
  const buf = Buffer.from(acct.value.data[0], 'base64');
  return {
    totalInsns: Number(buf.readBigUInt64LE(OFF_TOTAL_INSNS)),
    lastInsns: buf.readUInt32LE(OFF_LAST_INSNS),
    wram: buf.subarray(OFF_WRAM, OFF_WRAM + WRAM_BYTES),
    sig: buf.subarray(OFF_SIG, OFF_SIG + 64),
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
], { cuLimit: 100_000, getLogs: false });

console.log(`\n=== LIVE AGAVE 4.5.0: LEAN-GB SIGNER (32 KB + ON-CHAIN ED25519) ===`);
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
  const msgHex = fs.readFileSync(`${BUILD}/${c.hexFile}`, 'utf8').trim();
  await uploadRom(progAddr, romAcct, rom);

  const initRes = await sendTx([initIx(progAddr, romAcct.address, stateAcct.address)], { cuLimit: 50_000 });
  const initCu = extractProgCU(initRes.logs, progAddr);

  const frames = ref.frames;
  const outFrames = [];
  let sigHexOut = null;

  for (let fi = 0; fi < frames.length; fi++) {
    const rf = frames[fi];
    const joy = rf.joy;

    if (rf.signEd25519) {
      const t0 = Date.now();
      const stBefore = await readState(stateAcct.address);
      // Kick off BTN_A signing frame (render_ppu=0)
      await sendTx([stepFrameIx(progAddr, romAcct.address, stateAcct.address, joy, 35000, 0)], { cuLimit: 1_400_000, getLogs: false });
      let signTxs = 1;
      let nonce = 1;
      // Pipeline batches of 32 txs until on-chain status == 0xA1 (SIGNED!)
      while (true) {
        const cur = await readState(stateAcct.address);
        if (cur.wram[0] === 0xA1) break;
        if (signTxs > 1600) throw new Error(`${c.name}: on-chain Ed25519 did not finish in 1600 txs (status=0x${cur.wram[0].toString(16)})`);
        const doneInsns = cur.totalInsns - stBefore.totalInsns;
        const expTotal = 17_850_000;
        const perIx = (doneInsns >= 1_450_000 && doneInsns <= 13_000_000) ? 56000 : 43000;
        const remainingEst = Math.max(1, Math.ceil((expTotal - doneInsns) / (perIx * 2)));
        const batch = remainingEst > 32 ? 28 : Math.max(1, remainingEst);
        signTxs += await sendSigningBatch(progAddr, romAcct.address, stateAcct.address, batch, nonce, perIx);
        nonce += batch;
      }
      // Final frame with render_ppu=1 to render the SIGNED! ED25519 screen
      const finalRes = await sendTx([stepFrameIx(progAddr, romAcct.address, stateAcct.address, 0, 25000, 1)], { cuLimit: 400_000 });
      const finalCu = extractProgCU(finalRes.logs, progAddr);
      const st = await readState(stateAcct.address);
      const signInsns = st.totalInsns - stBefore.totalInsns;
      const elapsedS = ((Date.now() - t0) / 1000).toFixed(1);

      const expFb = Buffer.from(rf.fbHex, 'hex');
      const expWram = Buffer.from(rf.wramHex, 'hex');
      const pxDiffs = countPixelDiffs(st.fb, expFb);
      const wramMatch = st.wram.toString('hex') === expWram.toString('hex');
      const sigHex = st.sig.toString('hex');
      const sigMatch = sigHex === rf.sigHex;
      const cryptoOk = verifyEd25519(c.walletHex, msgHex, st.sig);

      if (pxDiffs !== 0 || !wramMatch || !sigMatch || !cryptoOk) {
        throw new Error(
          `${c.name} ON-CHAIN ED25519 MISMATCH: pxDiffs=${pxDiffs} wramMatch=${wramMatch} sigMatch=${sigMatch} cryptoOk=${cryptoOk}\n` +
          `  got sig=${sigHex}\n  exp sig=${rf.sigHex}`
        );
      }
      sigHexOut = sigHex;
      outFrames.push({
        joy,
        cu: finalCu,
        insns: signInsns,
        signTxs,
        signSeconds: Number(elapsedS),
        signEd25519: true,
        status: st.wram[0],
        pxDiffs,
        sigHex,
        wramHex: st.wram.toString('hex'),
        fbHex: st.fb.toString('hex'),
      });
    } else {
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
    }
  }

  const last = outFrames[outFrames.length - 1];
  dump.cases[c.name] = {
    romFile: c.romFile,
    action: c.action,
    initCu,
    frames: outFrames,
    ...(sigHexOut ? { sigHex: sigHexOut } : {}),
  };

  const sigInfo = last.signEd25519
    ? ` | ON-CHAIN ED25519 VERIFIED (${last.signTxs} txs, ${last.signSeconds}s, sig=${sigHexOut.slice(0, 16)}...)`
    : '';
  console.log(
    `  [PASS] ${c.romFile.padEnd(32)} | Init=${String(initCu).padStart(4)} CU | ${outFrames.length} frames | ` +
    `F0=${outFrames[0].cu.toLocaleString().padStart(7)} CU | final st=0x${last.status.toString(16)} | 0/${FB_PIXELS} px diffs${sigInfo}`
  );
}

fs.writeFileSync(`${BUILD}/agave_frames.json`, JSON.stringify(dump, null, 2));
console.log(`\nALL ${meta.cases.length} LEAN-GB SIGNER ROMS + ON-CHAIN ED25519 VERIFIED LIVE ON AGAVE 4.5.0!`);
