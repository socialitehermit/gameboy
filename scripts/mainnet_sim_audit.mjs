#!/usr/bin/env node
/**
 * Read-only audit of the live Solana mainnet deployment of gameboy.so.
 *
 *   - Verifies program + ProgramData + ROM accounts (owner, size, executable,
 *     upgrade authority, lamports/rent, sha256 vs local files).
 *   - Measures exact compute-unit costs on the LIVE RPC with
 *     simulateTransaction (sigVerify:false, replaceRecentBlockhash:true).
 *   - NEVER calls sendTransaction and never spends SOL. Ephemeral StateAcct
 *     keypairs exist only inside simulated transactions.
 *   - Checks browser CORS / rate-limit behavior and the site CSP connect-src.
 *   - Cross-checks the on-chain emulator against docs/gb.js for Tetris boot.
 *
 * Env overrides:
 *   RPC_URL           default: docs/deployment.json rpcUrl
 *   DEPLOYMENT_PATH   default: docs/deployment.json
 *   RPC_PACE_MS       default: 1400 (RPC provider key is limited to ~1 req/s)
 *   SIM_PAYER         optional system-owned funded fee payer address for simulations
 *   JSON_OUT          optional path to also write the structured results as JSON
 *
 * Note on the simulation fee payer: simulateTransaction with sigVerify:false
 * still charges/checks the fee payer's lamports for createAccount, so a real
 * funded system-owned account must be used as the fee payer. The transaction is
 * only simulated: no lamports move and no state is persisted. The known
 * address below is a large circulating system account; if it is unsuitable the
 * script falls back to getLargestAccounts.
 */
import {
  AccountRole,
  address,
  appendTransactionMessageInstructions,
  createSolanaRpc,
  createTransactionMessage,
  generateKeyPairSigner,
  getAddressDecoder,
  getAddressEncoder,
  getBase64EncodedWireTransaction,
  pipe,
  setTransactionMessageFeePayerSigner,
  setTransactionMessageLifetimeUsingBlockhash,
  signTransactionMessageWithSigners,
} from '@solana/kit';
import crypto from 'crypto';
import fs from 'fs';
import path from 'path';
import { fileURLToPath } from 'url';
import { GameBoy } from '../docs/gb.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const DEPLOYMENT_PATH = process.env.DEPLOYMENT_PATH || path.join(ROOT, 'docs', 'deployment.json');
const deployment = JSON.parse(fs.readFileSync(DEPLOYMENT_PATH, 'utf8'));
const RPC_URL = process.env.RPC_URL || deployment.rpcUrl;
if (!RPC_URL) throw new Error('No RPC URL: set RPC_URL or deployment.json rpcUrl');
const PACE_MS = Number(process.env.RPC_PACE_MS ?? 1400);
const TEST_ORIGIN = process.env.TEST_ORIGIN || 'https://gameboy.hrmt.cc';
const PUBLIC_RPC = 'https://api.mainnet-beta.solana.com';
const KNOWN_SIM_PAYER = '3gd3dqgtJ4jWfBfLYTX67DALFetjc5iS72sCgRhCkW2u';

const STATE_SIZE = 22560;
const ROM_SIZE = 32768;
const IX_INIT = 0;
const IX_STEP_FRAME = 2;
const OFF_FRAME_COUNT = 48;
const OFF_TOTAL_INSNS = 56;
const OFF_LAST_INSNS = 72;
const OFF_INITIALIZED = 77;
const OFF_LY = 24;
const OFF_HALT_FF = 76;
const OFF_WRAM = 8320;
const OFF_FB = 16800;
const FB_SIZE = 5760;

const SYSTEM = address('11111111111111111111111111111111');
const COMPUTE_BUDGET = address('ComputeBudget111111111111111111111111111111');
const BPF_LOADER_UPGRADEABLE = 'BPFLoaderUpgradeab1e11111111111111111111111';
const EXPECTED_GENESIS_MAINNET = '5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d';
const SIG = '1111111111111111111111111111111111111111111111111111111111111111';

const addrEnc = getAddressEncoder();
const addrDec = getAddressDecoder();
const rpc = createSolanaRpc(RPC_URL);
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
const safeJson = (v) => JSON.stringify(v, (_, x) => (typeof x === 'bigint' ? x.toString() : x));
const shortKey = (u) => {
  const s = String(u);
  return s.length > 20 ? `${s.slice(0, 8)}…${s.slice(-6)}` : s;
};

// ---------------------------------------------------------------------------
// RPC wrapper with pacing + 429 backoff (RPC provider free-tier key is ~1 req/s)
// ---------------------------------------------------------------------------
const rpcStats = { calls: 0, retries429: 0 };
let lastRpcAt = 0;

async function rpcCall(label, fn) {
  for (let attempt = 0; attempt < 10; attempt++) {
    const wait = lastRpcAt + PACE_MS - Date.now();
    if (wait > 0) await sleep(wait);
    lastRpcAt = Date.now();
    try {
      rpcStats.calls++;
      return await fn();
    } catch (err) {
      const status = err?.context?.statusCode ?? err?.statusCode;
      const msg = String(err?.message || err);
      if (status === 429 || msg.includes('429')) {
        rpcStats.retries429++;
        await sleep(Math.min(12000, 1800 * (attempt + 1)));
        continue;
      }
      throw err;
    }
  }
  throw new Error(`${label}: exhausted retries after repeated HTTP 429`);
}

// ---------------------------------------------------------------------------
// Instruction encoding (matches docs/solana_gb.js and scripts/deploy_cluster.mjs)
// ---------------------------------------------------------------------------
function concat(...parts) {
  const out = new Uint8Array(parts.reduce((a, b) => a + b.length, 0));
  let o = 0;
  for (const p of parts) { out.set(p, o); o += p.length; }
  return out;
}
function u64le(n) { const b = new Uint8Array(8); new DataView(b.buffer).setBigUint64(0, BigInt(n), true); return b; }
function u32le(n) { const b = new Uint8Array(4); new DataView(b.buffer).setUint32(0, n >>> 0, true); return b; }
function u16le(n) { const b = new Uint8Array(2); new DataView(b.buffer).setUint16(0, n & 0xffff, true); return b; }

function setComputeUnitLimitIx(units) {
  return { programAddress: COMPUTE_BUDGET, accounts: [], data: concat(new Uint8Array([2]), u32le(units)) };
}
function createAccountIx(payerAddr, newAcctSigner, lamports, space, ownerAddr) {
  return {
    programAddress: SYSTEM,
    accounts: [
      { address: payerAddr, role: AccountRole.WRITABLE_SIGNER },
      { address: newAcctSigner.address, role: AccountRole.WRITABLE_SIGNER, signer: newAcctSigner },
    ],
    data: concat(u32le(0), u64le(lamports), u64le(space), addrEnc.encode(ownerAddr)),
  };
}
function initIx(programId, romAddr, stateAddr) {
  return {
    programAddress: programId,
    accounts: [
      { address: romAddr, role: AccountRole.READONLY },
      { address: stateAddr, role: AccountRole.WRITABLE },
    ],
    data: new Uint8Array([IX_INIT]),
  };
}
function stepFrameIx(programId, romAddr, stateAddr, joypadMask, maxInsns, renderPpu) {
  return {
    programAddress: programId,
    accounts: [
      { address: romAddr, role: AccountRole.READONLY },
      { address: stateAddr, role: AccountRole.WRITABLE },
    ],
    data: concat(new Uint8Array([IX_STEP_FRAME, joypadMask & 0xff]), u16le(maxInsns), new Uint8Array([renderPpu & 0xff])),
  };
}

// ---------------------------------------------------------------------------
// State decoding
// ---------------------------------------------------------------------------
function countNonzero(buf) {
  let n = 0;
  for (const b of buf) if (b !== 0) n++;
  return n;
}
function decodeState(buf) {
  if (!buf || buf.length < STATE_SIZE) return null;
  return {
    len: buf.length,
    frameCount: Number(buf.readBigUInt64LE(OFF_FRAME_COUNT)),
    totalInsns: Number(buf.readBigUInt64LE(OFF_TOTAL_INSNS)),
    lastInsns: buf.readUInt32LE(OFF_LAST_INSNS),
    initialized: buf[OFF_INITIALIZED],
    ly: buf[OFF_LY],
    haltFf: buf[OFF_HALT_FF],
    wram0: buf[OFF_WRAM],
    wram: [...buf.subarray(OFF_WRAM, OFF_WRAM + 4)],
    fbNonzero: countNonzero(buf.subarray(OFF_FB, OFF_FB + FB_SIZE)),
    sha256: crypto.createHash('sha256').update(buf).digest('hex'),
  };
}
function parseSimState(simValue) {
  const data = simValue?.accounts?.[0]?.data?.[0];
  if (!data) return null;
  return decodeState(Buffer.from(data, 'base64'));
}

// ---------------------------------------------------------------------------
// Simulation harness
// ---------------------------------------------------------------------------
let simPayer;
let simBlockhash;
const zeroSigSigner = {
  address: null,
  signTransactions: async (txs) => txs.map(() => ({ [String(simPayer)]: new Uint8Array(64) })),
};

async function pickSimPayer() {
  const candidates = [];
  if (process.env.SIM_PAYER) candidates.push(process.env.SIM_PAYER);
  candidates.push(KNOWN_SIM_PAYER);
  const seen = new Set();
  for (const cand of candidates) {
    if (seen.has(cand)) continue;
    seen.add(cand);
    let info;
    try {
      info = await rpcCall(`payer ${cand}`, () => rpc.getAccountInfo(address(cand), { encoding: 'base64', commitment: 'confirmed' }).send());
    } catch (err) {
      issues.push(`sim payer ${cand} lookup failed: ${err.message || err}`);
      continue;
    }
    if (info.value && !info.value.executable && info.value.owner === String(SYSTEM) && BigInt(info.value.lamports) >= 1_000_000_000n) {
      return address(cand);
    }
  }
  const largest = await rpcCall('getLargestAccounts', () => rpc.getLargestAccounts({ filter: 'circulating' }).send());
  for (const acct of largest.value.slice(0, 20)) {
    if (seen.has(acct.address)) continue;
    const info = await rpcCall(`payer ${acct.address}`, () => rpc.getAccountInfo(address(acct.address), { encoding: 'base64', commitment: 'confirmed' }).send());
    if (info.value && !info.value.executable && info.value.owner === String(SYSTEM) && BigInt(info.value.lamports) >= 1_000_000_000n) {
      return address(acct.address);
    }
  }
  throw new Error('No suitable system-owned simulation fee payer found');
}

async function buildSimTx(ixs, { includeStateAddr = null } = {}) {
  const msg = pipe(
    createTransactionMessage({ version: 'legacy' }),
    (m) => setTransactionMessageFeePayerSigner(zeroSigSigner, m),
    (m) => setTransactionMessageLifetimeUsingBlockhash(simBlockhash, m),
    (m) => appendTransactionMessageInstructions(ixs, m),
  );
  const signed = await signTransactionMessageWithSigners(msg);
  const b64 = getBase64EncodedWireTransaction(signed);
  const config = { encoding: 'base64', sigVerify: false, replaceRecentBlockhash: true, commitment: 'confirmed' };
  if (includeStateAddr) config.accounts = { encoding: 'base64', addresses: [includeStateAddr] };
  return rpcCall('simulateTransaction', () => rpc.simulateTransaction(b64, config).send());
}

function parseSimResult(simValue, programIdStr, stateBuf) {
  const logs = simValue.logs || [];
  const re = new RegExp(`^Program ${programIdStr} consumed (\\d+) of (\\d+) compute units$`);
  const invocations = [];
  for (const line of logs) {
    const m = re.exec(line);
    if (m) invocations.push({ consumed: Number(m[1]), limit: Number(m[2]) });
  }
  const programCu = invocations.reduce((a, b) => a + b.consumed, 0);
  return {
    ok: simValue.err == null,
    err: simValue.err == null ? null : safeJson(simValue.err),
    txTotalCu: simValue.unitsConsumed == null ? null : Number(simValue.unitsConsumed),
    programCu,
    invocations,
    state: parseSimState(simValue),
    logsTail: simValue.err == null ? undefined : logs.slice(-8),
  };
}

/** Simulate createAccount + init + optional stepFrames on a throwaway StateAcct. */
async function simulateFlow({ label, romAddr, programId, stateRent, frames = [], init = true, create = true, cuLimit = 1_400_000, keepState = true }) {
  const state = await generateKeyPairSigner();
  const ixs = [setComputeUnitLimitIx(cuLimit)];
  if (create) ixs.push(createAccountIx(simPayer, state, stateRent, STATE_SIZE, programId));
  if (init) ixs.push(initIx(programId, romAddr, state.address));
  for (const f of frames) ixs.push(stepFrameIx(programId, romAddr, state.address, f.joy ?? 0, f.maxInsns, f.render ?? 0));
  const sim = await buildSimTx(ixs, { includeStateAddr: keepState ? state.address : null });
  return { label, ...parseSimResult(sim.value, String(programId), null), frames };
}

// ---------------------------------------------------------------------------
// Output helpers
// ---------------------------------------------------------------------------
const issues = [];
const warnings = [];
const results = {};

function printTable(headers, rows) {
  const widths = headers.map((h, i) => Math.max(String(h).length, ...rows.map((r) => String(r[i] ?? '').length)));
  const line = (cells) => cells.map((c, i) => String(c ?? '').padEnd(widths[i])).join(' | ');
  console.log(line(headers));
  console.log(widths.map((w) => '-'.repeat(w)).join('-+-'));
  for (const r of rows) console.log(line(r));
}
function sol(lamports) { return (Number(lamports) / 1e9).toFixed(9); }
function fmt(n) { return n == null ? '-' : Number(n).toLocaleString('en-US'); }

// ---------------------------------------------------------------------------
// Local emulator reference (docs/gb.js) - no RPC
// ---------------------------------------------------------------------------
function localReference() {
  const out = { available: false };
  try {
    const rom = new Uint8Array(fs.readFileSync(path.join(ROOT, 'docs', 'roms', 'gb_tetris.gb')));
    const boot = new GameBoy(rom);
    boot.init();
    boot.stepFrame(0, 25000, 1);
    const bootState = Buffer.from(boot.state);
    out.available = true;
    out.tetrisBootStateSha256 = crypto.createHash('sha256').update(bootState).digest('hex');
    out.tetrisBootState = decodeState(bootState);

    // Boot tx + one 5000-insn step (matches the on-chain boot+5k simulation).
    const one = new GameBoy(rom);
    one.init();
    one.stepFrame(0, 25000, 1);
    one.stepFrame(0, 5000, 0);
    out.tetrisBootPlus5kState = decodeState(Buffer.from(one.state));

    // Replicate on-chain batches: boot tx then 5 batches of 6 x stepFrame(5000, render last).
    const batch = new GameBoy(rom);
    batch.init();
    batch.stepFrame(0, 25000, 1);
    let prevFb = Buffer.from(batch.state.subarray(OFF_FB, OFF_FB + FB_SIZE));
    let fbChanges = 0;
    for (let b = 0; b < 5; b++) {
      for (let i = 0; i < 6; i++) {
        batch.stepFrame(0, 5000, i === 5 ? 1 : 0);
        const fb = Buffer.from(batch.state.subarray(OFF_FB, OFF_FB + FB_SIZE));
        if (!fb.equals(prevFb)) { fbChanges++; prevFb = fb; }
      }
    }
    out.tetrisAfter30x5000 = { ...decodeState(Buffer.from(batch.state)), fbChanges };

    // Long-run progression at different maxInsns (600 steps, boot then steps).
    out.progression = {};
    for (const maxInsns of [5000, 16416, 16500, 16540, 16600, 20000, 25000, 30000]) {
      const g = new GameBoy(rom);
      g.init();
      g.stepFrame(0, 25000, 1);
      let prev = Buffer.from(g.state.subarray(OFF_FB, OFF_FB + FB_SIZE));
      let changes = 0;
      for (let i = 1; i <= 600; i++) {
        g.stepFrame(0, maxInsns, 1);
        const fb = Buffer.from(g.state.subarray(OFF_FB, OFF_FB + FB_SIZE));
        if (!fb.equals(prev)) { changes++; prev = fb; }
      }
      out.progression[maxInsns] = { fbChanges: changes, ...decodeState(Buffer.from(g.state)) };
    }
  } catch (err) {
    out.error = String(err.message || err);
  }
  return out;
}

// ---------------------------------------------------------------------------
// Main
// ---------------------------------------------------------------------------
async function main() {
  const programId = address(deployment.programId);
  const programIdStr = String(programId);
  const roms = deployment.roms || {};
  const tetris = roms.tetris;
  const signerEntries = Object.entries(roms).filter(([id]) => id !== 'tetris');

  console.log('=== Mainnet read-only simulation audit ===');
  console.log(`RPC: ${RPC_URL.replace(/\/[^/]+\/?$/, '/<redacted-key>')}`);
  console.log(`Program: ${programIdStr}`);
  console.log(`Mode: simulateTransaction only (no sendTransaction)\n`);

  // ---- 1. Cluster + program + ProgramData ----
  const genesis = await rpcCall('getGenesisHash', () => rpc.getGenesisHash().send());
  if (genesis !== EXPECTED_GENESIS_MAINNET) {
    issues.push(`RPC genesis hash mismatch: ${genesis} (expected mainnet ${EXPECTED_GENESIS_MAINNET})`);
  }

  const progInfo = (await rpcCall('getAccountInfo program', () => rpc.getAccountInfo(programId, { encoding: 'base64', commitment: 'confirmed' }).send())).value;
  if (!progInfo) {
    issues.push(`Program account ${programIdStr} not found`);
    throw new Error('Program account missing');
  }
  const progDataBuf = Buffer.from(progInfo.data[0], 'base64');
  const progTag = progDataBuf.length >= 4 ? progDataBuf.readUInt32LE(0) : -1;
  let programDataAddr = null;
  let programDataInfo = null;
  let programDataBuf = null;
  if (progDataBuf.length === 36 && progTag === 2) {
    programDataAddr = addrDec.decode(progDataBuf.subarray(4, 36));
    programDataInfo = (await rpcCall('getAccountInfo programData', () => rpc.getAccountInfo(address(programDataAddr), { encoding: 'base64', commitment: 'confirmed' }).send())).value;
    if (programDataInfo) programDataBuf = Buffer.from(programDataInfo.data[0], 'base64');
  } else {
    issues.push(`Program account data is not an upgradeable-loader Program (len=${progDataBuf.length}, tag=${progTag})`);
  }

  let programData = null;
  if (programDataBuf) {
    const pdTag = programDataBuf.readUInt32LE(0);
    const slot = programDataBuf.readBigUInt64LE(4);
    const hasAuthority = programDataBuf[12] === 1;
    const authority = hasAuthority ? addrDec.decode(programDataBuf.subarray(13, 45)) : null;
    const elf = programDataBuf.subarray(45);
    const elfSha = crypto.createHash('sha256').update(elf).digest('hex');
    let localElfSha = null;
    const localSo = path.join(ROOT, 'emulator', 'build', 'gameboy.so');
    if (fs.existsSync(localSo)) localElfSha = crypto.createHash('sha256').update(fs.readFileSync(localSo)).digest('hex');
    programData = {
      address: programDataAddr,
      owner: programDataInfo.owner,
      lamports: programDataInfo.lamports,
      size: programDataBuf.length,
      tag: pdTag,
      slot: Number(slot),
      authority,
      elfBytes: elf.length,
      elfSha256: elfSha,
      localElfSha256: localElfSha,
      elfShaMatchesLocal: localElfSha ? elfSha === localElfSha : null,
    };
    if (pdTag !== 3) issues.push(`ProgramData tag=${pdTag}, expected 3`);
    if (programDataInfo.owner !== BPF_LOADER_UPGRADEABLE) issues.push(`ProgramData owner ${programDataInfo.owner} != upgradeable loader`);
    if (deployment.elfBytes != null && elf.length !== deployment.elfBytes) issues.push(`ELF bytes ${elf.length} != deployment.json elfBytes ${deployment.elfBytes}`);
    if (localElfSha && elfSha !== localElfSha) issues.push(`On-chain ELF sha256 ${elfSha} != local gameboy.so ${localElfSha}`);
  }

  // ---- 2. ROM accounts ----
  const rentState = BigInt(await rpcCall('rent 22560', () => rpc.getMinimumBalanceForRentExemption(BigInt(STATE_SIZE)).send()));
  const stateRent = rentState;
  const rentRom = BigInt(await rpcCall('rent 32768', () => rpc.getMinimumBalanceForRentExemption(BigInt(ROM_SIZE)).send()));

  const uniqueRomAddrs = [...new Set(Object.values(roms).map((r) => r.pubkey))];
  const romChecks = {};
  for (const romAddrStr of uniqueRomAddrs) {
    const info = (await rpcCall(`rom ${shortKey(romAddrStr)}`, () => rpc.getAccountInfo(address(romAddrStr), { encoding: 'base64', commitment: 'confirmed' }).send())).value;
    if (!info) {
      issues.push(`ROM account ${romAddrStr} not found`);
      continue;
    }
    const data = Buffer.from(info.data[0], 'base64');
    const sha = crypto.createHash('sha256').update(data).digest('hex');
    const entries = Object.entries(roms).filter(([, r]) => r.pubkey === romAddrStr);
    let localSha = null;
    const file = entries[0][1].file;
    const localFile = path.join(ROOT, 'docs', 'roms', file);
    if (fs.existsSync(localFile)) localSha = crypto.createHash('sha256').update(fs.readFileSync(localFile)).digest('hex');
    const rec = {
      address: romAddrStr,
      owner: info.owner,
      executable: info.executable,
      size: data.length,
      lamports: String(info.lamports),
      sol: sol(info.lamports),
      sha256: sha,
      localFile: file,
      localSha256: localSha,
      localShaMatches: localSha ? sha === localSha : null,
      entries: entries.map(([id]) => id),
    };
    romChecks[romAddrStr] = rec;
    if (info.owner !== programIdStr) issues.push(`ROM ${romAddrStr} owner ${info.owner} != program ${programIdStr}`);
    if (data.length !== ROM_SIZE) issues.push(`ROM ${romAddrStr} size ${data.length} != ${ROM_SIZE}`);
    if (localSha && sha !== localSha) issues.push(`ROM ${romAddrStr} sha256 ${sha} != local ${file} ${localSha}`);
    if (BigInt(info.lamports) < rentRom) issues.push(`ROM ${romAddrStr} lamports ${info.lamports} below rent ${rentRom}`);
    for (const [id, r] of entries) {
      if (r.size != null && r.size !== data.length) issues.push(`deployment.roms.${id}.size ${r.size} != on-chain ${data.length}`);
      if (r.sha256 && r.sha256 !== sha) issues.push(`deployment.roms.${id}.sha256 != on-chain ${sha}`);
    }
  }

  // ---- Verification table ----
  console.log('--- On-chain verification ---');
  const verRows = [
    ['genesis', genesis === EXPECTED_GENESIS_MAINNET ? 'OK' : 'MISMATCH', genesis],
    ['program executable', progInfo.executable ? 'OK' : 'FAIL', String(progInfo.executable)],
    ['program owner', progInfo.owner === BPF_LOADER_UPGRADEABLE ? 'OK' : 'FAIL', progInfo.owner],
    ['program size', progDataBuf.length === 36 ? 'OK' : 'FAIL', `${progDataBuf.length} B (tag ${progTag})`],
    ['program lamports', 'INFO', `${progInfo.lamports} (${sol(progInfo.lamports)} SOL)`],
  ];
  if (programData) {
    verRows.push(
      ['programData', programData.tag === 3 && programData.owner === BPF_LOADER_UPGRADEABLE ? 'OK' : 'FAIL', `${shortKey(programData.address)} tag=${programData.tag} owner=${shortKey(programData.owner)}`],
      ['upgrade authority', programData.authority ? 'INFO' : 'INFO', programData.authority || 'immutable (none)'],
      ['ELF bytes', deployment.elfBytes == null || programData.elfBytes === deployment.elfBytes ? 'OK' : 'FAIL', `${programData.elfBytes} (deployment.json: ${deployment.elfBytes})`],
      ['ELF sha256', programData.elfShaMatchesLocal == null ? 'INFO' : (programData.elfShaMatchesLocal ? 'OK' : 'MISMATCH'), `${programData.elfSha256}${programData.localElfSha256 ? ` local=${programData.localElfSha256}` : ''}`],
    );
  }
  for (const [romAddrStr, rec] of Object.entries(romChecks)) {
    verRows.push(
      [`ROM ${shortKey(romAddrStr)} (${rec.entries.join(',')})`, rec.owner === programIdStr && rec.size === ROM_SIZE && rec.localShaMatches !== false ? 'OK' : 'FAIL', `${rec.size} B, owner=${shortKey(rec.owner)}, ${rec.sol} SOL`],
      [`ROM sha256 ${shortKey(romAddrStr)}`, rec.localShaMatches === false ? 'MISMATCH' : 'OK', `${rec.sha256}${rec.localSha256 ? ` local=${rec.localSha256}` : ''}`],
    );
  }
  verRows.push(
    ['rent 22,560 B StateAcct', 'INFO', `${rentState} lamports = ${sol(rentState)} SOL`],
    ['rent 32,768 B ROM', 'INFO', `${rentRom} lamports = ${sol(rentRom)} SOL`],
  );
  printTable(['Check', 'Result', 'Evidence'], verRows);
  results.verification = { genesis, program: { executable: progInfo.executable, owner: progInfo.owner, lamports: String(progInfo.lamports), dataLen: progDataBuf.length, tag: progTag }, programData, roms: romChecks, rentState: String(rentState), rentRom: String(rentRom) };
  results.rent = {
    stateSize: STATE_SIZE,
    stateRentLamports: String(rentState),
    stateRentSol: sol(rentState),
    romSize: ROM_SIZE,
    romRentLamports: String(rentRom),
    romRentSol: sol(rentRom),
    expectedStateRentSol: '0.0584',
  };
  if (rentState !== 58421600n) warnings.push(`StateAcct rent is ${rentState} lamports (${sol(rentState)} SOL); docs say ~0.0584 SOL (58,421,600 lamports expected on this cluster)`);

  // ---- 3. Payer + blockhash ----
  simPayer = await pickSimPayer();
  zeroSigSigner.address = simPayer;
  const payerInfo = (await rpcCall('payer balance', () => rpc.getAccountInfo(simPayer, { encoding: 'base64', commitment: 'confirmed' }).send())).value;
  simBlockhash = (await rpcCall('getLatestBlockhash', () => rpc.getLatestBlockhash({ commitment: 'confirmed' }).send())).value;
  console.log(`\nSimulation fee payer (read-only sim, no tx sent): ${simPayer} (${sol(payerInfo.lamports)} SOL)\n`);

  // ---- 4. Overhead calibration ----
  const cbOnly = await simulateFlow({ label: 'computeBudget-only', romAddr: address(tetris.pubkey), programId, stateRent, create: false, init: false, frames: [], cuLimit: 100_000, keepState: false });
  const createOnly = await simulateFlow({ label: 'createAccount-only', romAddr: address(tetris.pubkey), programId, stateRent, init: false, frames: [], cuLimit: 100_000, keepState: false });
  const initTetris = await simulateFlow({ label: 'create+init Tetris', romAddr: address(tetris.pubkey), programId, stateRent, frames: [], cuLimit: 100_000 });
  const initSigner = await simulateFlow({ label: 'create+init Signer', romAddr: address(roms[signerEntries[0][0]].pubkey), programId, stateRent, frames: [], cuLimit: 100_000 });

  const txOverheadCu = cbOnly.txTotalCu; // base tx cost for a 1-signer tx with ComputeBudget ix
  const initTetrisCu = initTetris.programCu;
  const initSignerCu = initSigner.programCu;
  const systemCreateCu = createOnly.txTotalCu - txOverheadCu;
  console.log('--- Overhead calibration (simulated) ---');
  printTable(['Simulation', 'tx unitsConsumed', 'program CU', 'derived'], [
    ['ComputeBudget ix only', fmt(cbOnly.txTotalCu), fmt(cbOnly.programCu), `base tx overhead = ${txOverheadCu} CU`],
    ['createAccount only', fmt(createOnly.txTotalCu), fmt(createOnly.programCu), `system createAccount = ${systemCreateCu} CU`],
    ['createAccount + init (Tetris)', fmt(initTetris.txTotalCu), fmt(initTetris.programCu), `init = ${initTetrisCu} CU`],
    ['createAccount + init (Signer)', fmt(initSigner.txTotalCu), fmt(initSigner.programCu), `init = ${initSignerCu} CU`],
  ]);
  results.overhead = {
    computeBudgetOnlyTxCu: cbOnly.txTotalCu,
    baseTxOverheadCu: txOverheadCu,
    systemCreateAccountCu: systemCreateCu,
    initTetrisCu,
    initSignerCu,
    initTetrisTxTotalCu: initTetris.txTotalCu,
    initSignerTxTotalCu: initSigner.txTotalCu,
  };

  // ---- 5. Boot simulations ----
  const tetrisAddr = address(tetris.pubkey);
  const bootTetris = await simulateFlow({
    label: 'Tetris boot', romAddr: tetrisAddr, programId, stateRent, cuLimit: 1_200_000,
    frames: [{ joy: tetris.bootJoy ?? 0, maxInsns: 25000, render: 1 }],
  });
  if (!bootTetris.ok) issues.push(`Tetris boot simulation failed: ${bootTetris.err}`);
  if (bootTetris.programCu !== tetris.bootCu) issues.push(`Tetris boot CU ${bootTetris.programCu} != deployment bootCu ${tetris.bootCu}`);

  const bootRows = [];
  const expectedBootState = { initialized: 1, frameCount: 1, totalInsns: 25000, lastInsns: 25000, wram0: 0 };
  if (bootTetris.ok && bootTetris.state) {
    for (const [k, v] of Object.entries(expectedBootState)) {
      if (bootTetris.state[k] !== v) issues.push(`Tetris boot state ${k}=${bootTetris.state[k]} != expected ${v}`);
    }
  }
  bootRows.push([
    'Tetris (gb_tetris.gb)',
    '0',
    fmt(bootTetris.programCu),
    fmt(bootTetris.txTotalCu),
    tetris.bootCu,
    bootTetris.programCu === tetris.bootCu ? 'MATCH' : 'MISMATCH',
    bootTetris.state ? `init=${bootTetris.state.initialized} frame=${bootTetris.state.frameCount} insns=${bootTetris.state.totalInsns} wram0=${bootTetris.state.wram0} fbNZ=${bootTetris.state.fbNonzero}` : 'no state',
  ]);
  results.boot = { tetris: bootTetris };

  const signerBoots = {};
  for (const [id, entry] of signerEntries) {
    const sim = await simulateFlow({
      label: `Signer boot ${id}`, romAddr: address(entry.pubkey), programId, stateRent, cuLimit: 1_200_000,
      frames: [{ joy: entry.bootJoy ?? 0, maxInsns: 25000, render: 1 }],
    });
    signerBoots[id] = sim;
    if (!sim.ok) issues.push(`Signer boot ${id} failed: ${sim.err}`);
    if (sim.programCu !== entry.bootCu) issues.push(`Signer boot ${id} CU ${sim.programCu} != deployment bootCu ${entry.bootCu}`);
    const expVer = { v2_pq: 3, legacy_multi_danger: 0, v0_alt: 1, v1: 2 }[id];
    if (sim.ok && sim.state) {
      if (sim.state.initialized !== 1) issues.push(`Signer boot ${id} initialized=${sim.state.initialized}`);
      if (sim.state.wram0 !== 0x01) issues.push(`Signer boot ${id} status byte wram[0]=0x${sim.state.wram0.toString(16)}, expected 0x01`);
      if (expVer != null && sim.state.wram[1] !== expVer) issues.push(`Signer boot ${id} version wram[1]=${sim.state.wram[1]}, expected ${expVer}`);
    }
    bootRows.push([
      `Signer ${id} (${entry.file})`,
      String(entry.bootJoy),
      fmt(sim.programCu),
      fmt(sim.txTotalCu),
      entry.bootCu,
      sim.programCu === entry.bootCu ? 'MATCH' : 'MISMATCH',
      sim.state ? `init=${sim.state.initialized} st=0x0${sim.state.wram0.toString(16)} ver=${sim.state.wram[1]} insns=${sim.state.totalInsns}` : (sim.err || 'no state'),
    ]);
  }
  results.boot.signers = signerBoots;

  console.log('\n--- Boot simulations (createAccount + init + stepFrame(joy, 25000, render=1), cuLimit 1,200,000) ---');
  printTable(['Cartridge', 'bootJoy', 'program CU', 'tx unitsConsumed', 'deployment bootCu', 'Match', 'Post-state'], bootRows);

  // On-chain boot + one 5000-insn step, compared with local gb.js
  const bootPlus5k = await simulateFlow({
    label: 'Tetris boot + 5000 step', romAddr: tetrisAddr, programId, stateRent, cuLimit: 1_400_000,
    frames: [{ joy: 0, maxInsns: 25000, render: 1 }, { joy: 0, maxInsns: 5000, render: 0 }],
  });
  results.bootPlus5k = bootPlus5k;
  if (!bootPlus5k.ok) warnings.push(`Tetris boot+5k simulation failed: ${bootPlus5k.err}`);

  // ---- 6. Single stepFrame CU calibration ----
  const singleSteps = {};
  for (const [maxInsns, render] of [[3000, 0], [3000, 1], [4000, 0], [4000, 1], [5000, 0], [5000, 1], [16540, 1], [20000, 1], [30000, 1], [32000, 1]]) {
    const sim = await simulateFlow({
      label: `step ${maxInsns}/${render}`, romAddr: tetrisAddr, programId, stateRent, cuLimit: 1_400_000,
      frames: [{ joy: 0, maxInsns, render }],
    });
    // stepFrame CU = programCu - initCu (init is measured separately)
    singleSteps[`${maxInsns}_${render}`] = { ...sim, stepCu: sim.programCu - initTetrisCu };
  }
  results.singleSteps = singleSteps;

  // Active-gameplay probe: warm through 5x3000 to turn the LCD on / enter the
  // busy-wait loop, then measure a 15,000-insn stepFrame with render 0 and 1.
  // (The combined tx still fits under 1.4M CU; it measures the ~50 CU/insn
  // steady-state cost that later frames of a batch exhibit, unlike the cheaper
  // init-code path.)
  const warmFrames = Array.from({ length: 5 }, () => ({ joy: 0, maxInsns: 3000, render: 0 }));
  const activeProbeR0 = await simulateFlow({
    label: 'active probe 5x3000 + 15000 r0', romAddr: tetrisAddr, programId, stateRent, cuLimit: 1_400_000,
    frames: [...warmFrames, { joy: 0, maxInsns: 15000, render: 0 }],
  });
  const activeProbeR1 = await simulateFlow({
    label: 'active probe 5x3000 + 15000 r1', romAddr: tetrisAddr, programId, stateRent, cuLimit: 1_400_000,
    frames: [...warmFrames, { joy: 0, maxInsns: 15000, render: 1 }],
  });
  const activeFrameR0 = activeProbeR0.ok ? activeProbeR0.invocations.at(-1)?.consumed : null;
  const activeFrameR1 = activeProbeR1.ok ? activeProbeR1.invocations.at(-1)?.consumed : null;
  const activeCuPerInsn = activeFrameR0 != null ? activeFrameR0 / 15000 : null;
  const activeRenderCost = activeFrameR0 != null && activeFrameR1 != null ? activeFrameR1 - activeFrameR0 : null;
  results.activeProbe = { r0: activeProbeR0, r1: activeProbeR1, activeCuPerInsn, activeRenderCost };

  // ---- 7. Tetris batch CU matrix (createAccount + init + N stepFrames) ----
  async function runBatch({ maxInsns, framesPerTx, cuLimit = 1_400_000, firstFrameExtra = 0, label = null }) {
    const frames = [];
    for (let i = 0; i < framesPerTx; i++) {
      frames.push({
        joy: 0,
        maxInsns: maxInsns + (i === 0 ? firstFrameExtra : 0),
        render: i === framesPerTx - 1 ? 1 : 0,
      });
    }
    const sim = await simulateFlow({ label: label || `batch ${framesPerTx}x${maxInsns}`, romAddr: tetrisAddr, programId, stateRent, cuLimit, frames });
    const stepFramesCu = sim.ok ? sim.programCu - initTetrisCu : null;
    const liveBatchEstCu = stepFramesCu == null ? null : stepFramesCu + txOverheadCu;
    const headroom = liveBatchEstCu == null ? null : cuLimit - liveBatchEstCu;
    return {
      maxInsns,
      framesPerTx,
      firstFrameExtra,
      cuLimit,
      ...sim,
      stepFramesCu,
      liveBatchEstCu,
      headroom,
      frames,
    };
  }

  const batch5000 = [];
  for (const n of [6, 8, 10, 12, 16, 20, 24]) batch5000.push(await runBatch({ maxInsns: 5000, framesPerTx: n }));
  results.batch5000 = batch5000;

  const batchVariants = [];
  for (const n of [8, 10, 12]) batchVariants.push(await runBatch({ maxInsns: 4000, framesPerTx: n }));
  for (const n of [8, 10, 12, 16]) batchVariants.push(await runBatch({ maxInsns: 3000, framesPerTx: n }));
  // App adds tickNonce (0..255) to the first frame's maxInsns.
  batchVariants.push(await runBatch({ maxInsns: 5000, framesPerTx: 6, firstFrameExtra: 255, label: 'batch 6x5000+nonce' }));
  batchVariants.push(await runBatch({ maxInsns: 4000, framesPerTx: 8, firstFrameExtra: 255, label: 'batch 8x4000+nonce' }));
  batchVariants.push(await runBatch({ maxInsns: 3000, framesPerTx: 10, firstFrameExtra: 255, label: 'batch 10x3000+nonce' }));
  // Viable per-frame budget for Tetris (needs >= ~16,540 insns to cross VBlank) and 2-frame candidates.
  const twoFrame16540 = await runBatch({ maxInsns: 16540, framesPerTx: 2, label: 'batch 2x16540' });
  const twoFrame16540Nonce = await runBatch({ maxInsns: 16540, framesPerTx: 2, firstFrameExtra: 255, label: 'batch 2x16540+nonce' });
  const oneFrame30000 = await runBatch({ maxInsns: 30000, framesPerTx: 1, label: 'batch 1x30000' });
  const oneFrame30000Nonce = await runBatch({ maxInsns: 30000, framesPerTx: 1, firstFrameExtra: 255, label: 'batch 1x30000+nonce' });
  batchVariants.push(twoFrame16540, twoFrame16540Nonce, oneFrame30000, oneFrame30000Nonce);
  results.batchVariants = batchVariants;

  console.log('\n--- Tetris batch worst case: createAccount + init + N x stepFrame(joy=0, maxInsns, render last=1), cuLimit 1,400,000 ---');
  const batchRows = [...batch5000, ...batchVariants].map((b) => [
    `${b.framesPerTx}x${b.maxInsns}${b.firstFrameExtra ? ` (+${b.firstFrameExtra} nonce)` : ''}`,
    b.ok ? 'OK' : 'FAIL',
    fmt(b.txTotalCu),
    fmt(b.programCu),
    fmt(b.stepFramesCu),
    fmt(b.liveBatchEstCu),
    b.ok && b.headroom != null ? fmt(b.headroom) : '-',
    b.ok ? `frame=${b.state?.frameCount} insns=${b.state?.totalInsns}` : (b.err || ''),
  ]);
  printTable(['Batch (N x maxInsns)', 'Result', 'tx unitsConsumed', 'program CU (incl init)', 'N stepFrames CU', 'est. live batch CU', 'headroom', 'State / error'], batchRows);

  console.log('\n--- Single stepFrame CU (create+init+1 step; stepFrame CU = program CU - init) ---');
  printTable(['maxInsns / render', 'stepFrame CU', 'CU per insn'], Object.entries(singleSteps).map(([k, s]) => {
    const [mi, r] = k.split('_').map(Number);
    return [`${mi} / render=${r}`, fmt(s.stepCu), s.ok ? (s.stepCu / mi).toFixed(3) : s.err];
  }));
  const cuPerInsn = (() => {
    const a = singleSteps['5000_0'];
    const b = singleSteps['3000_0'];
    if (a?.ok && b?.ok) return (a.stepCu - b.stepCu) / 2000;
    return null;
  })();
  const renderCost = (() => {
    const a = singleSteps['5000_1'];
    const b = singleSteps['5000_0'];
    if (a?.ok && b?.ok) return a.stepCu - b.stepCu;
    return null;
  })();
  results.calibration = { cuPerInsn, renderCost, singleStepCus: Object.fromEntries(Object.entries(singleSteps).map(([k, v]) => [k, v.stepCu])) };
  console.log(`Derived: ~${cuPerInsn?.toFixed(3)} CU/insn, render PPU last frame ~${fmt(renderCost)} CU, base tx overhead ${txOverheadCu} CU, init ${initTetrisCu} CU`);

  // ---- 8. Local reference (docs/gb.js) ----
  const local = localReference();
  results.localReference = local;
  console.log('\n--- Local emulator reference (docs/gb.js, matches on-chain state layout) ---');
  if (!local.available) {
    warnings.push(`Local gb.js reference unavailable: ${local.error}`);
  } else {
    const bootParity = bootTetris.state && bootTetris.state.sha256 === local.tetrisBootStateSha256;
    if (!bootParity) warnings.push('On-chain Tetris boot state sha256 differs from local docs/gb.js boot state');
    printTable(['Check', 'Result', 'Evidence'], [
      ['On-chain vs local Tetris boot state', bootParity ? 'IDENTICAL' : 'DIFF', `${bootTetris.state?.sha256 || '-'} vs ${local.tetrisBootStateSha256}`],
      ['On-chain vs local Tetris boot+5000 state', bootPlus5k.ok && bootPlus5k.state && bootPlus5k.state.sha256 === local.tetrisBootPlus5kState?.sha256 ? 'IDENTICAL' : 'DIFF', `${bootPlus5k.state?.sha256 || '-'} vs ${local.tetrisBootPlus5kState?.sha256 || '-'} | on-chain frame=${bootPlus5k.state?.frameCount} LY=${bootPlus5k.state?.ly} fbNZ=${bootPlus5k.state?.fbNonzero}`],
      ['Local 5 batches x 6x5000 after boot', `fbChanges=${local.tetrisAfter30x5000.fbChanges}`, `frame=${local.tetrisAfter30x5000.frameCount} LY=${local.tetrisAfter30x5000.ly} fbNZ=${local.tetrisAfter30x5000.fbNonzero}`],
    ]);
    const progRows = Object.entries(local.progression).map(([mi, p]) => [
      mi,
      p.fbChanges,
      p.ly,
      p.fbNonzero,
      p.frameCount,
      p.wram.join(','),
    ]);
    printTable(['maxInsns (600 steps)', 'fb changes', 'LY', 'fb nonzero bytes', 'frameCount', 'wram[0..3]'], progRows);
  }

  // ---- 9. Recommendation ----
  const localMinViable = local.available
    ? Math.min(...Object.entries(local.progression).filter(([, p]) => p.fbChanges > 0).map(([mi]) => Number(mi)))
    : null;
  const worstRender = Math.max(renderCost ?? 0, activeRenderCost ?? 0);
  const nonceWorstInsns = 255; // app adds tickNonce (0..255) to the first frame's maxInsns
  const worstBatchCuFor = (maxInsns, cuPerInsnVal = activeCuPerInsn) => {
    if (cuPerInsnVal == null) return null;
    return Math.round(maxInsns * cuPerInsnVal + nonceWorstInsns * cuPerInsnVal + worstRender + txOverheadCu);
  };
  const SAFETY_MARGIN_CU = 50_000; // keep ~3.5% headroom for state-dependent opcode/render cost
  const safeMaxInsns = activeCuPerInsn != null
    ? Math.floor((1_400_000 - txOverheadCu - nonceWorstInsns * activeCuPerInsn - worstRender - SAFETY_MARGIN_CU) / activeCuPerInsn)
    : null;
  const recommendedMaxInsns = safeMaxInsns != null ? Math.floor(safeMaxInsns / 1000) * 1000 : null;
  const recommended = (recommendedMaxInsns != null && localMinViable != null && recommendedMaxInsns >= localMinViable)
    ? {
        framesPerTx: 1,
        maxInsns: recommendedMaxInsns,
        cuLimit: 1_400_000,
        worstCaseBatchCu: worstBatchCuFor(recommendedMaxInsns),
        headroom: 1_400_000 - worstBatchCuFor(recommendedMaxInsns),
      }
    : null;
  results.recommendationCandidates = { activeCuPerInsn, activeRenderCost, worstRender, safeMaxInsns, recommendedMaxInsns, localMinViable };

  // Configured Tetris on-chain settings from docs/app.js (read-only) so warnings
  // reflect what the site actually ships instead of hardcoded values.
  const configuredTetrisOnchain = (() => {
    try {
      const appJs = fs.readFileSync(path.join(ROOT, 'docs', 'app.js'), 'utf8');
      const m = /id:\s*['"]tetris['"][^\n]*?onchain:\s*\{([^}]*)\}/.exec(appJs);
      if (!m) return { error: 'CARTRIDGES tetris onchain config not found' };
      const num = (key) => {
        const v = new RegExp(`${key}\\s*:\\s*(\\d[\\d_]*)`).exec(m[1]);
        return v ? Number(v[1].replace(/_/g, '')) : null;
      };
      return {
        framesPerTx: num('framesPerTx'),
        maxInsns: num('maxInsns'),
        cuLimit: num('cuLimit'),
      };
    } catch (err) {
      return { error: String(err.message || err) };
    }
  })();
  results.configuredTetrisOnchain = configuredTetrisOnchain;

  // ---- 10. CORS / browser behavior ----
  const cors = { preflight: null, postWithOrigin: null, postWithoutOrigin: null, publicRpc: null, rateLimitBurst: [], csp: null };
  async function rawFetch(url, opts, timeoutMs = 15000) {
    const t0 = Date.now();
    try {
      const res = await fetch(url, { ...opts, signal: AbortSignal.timeout(timeoutMs) });
      const text = await res.text();
      return {
        status: res.status,
        ms: Date.now() - t0,
        headers: {
          acao: res.headers.get('access-control-allow-origin'),
          acam: res.headers.get('access-control-allow-methods'),
          acah: res.headers.get('access-control-allow-headers'),
          acac: res.headers.get('access-control-allow-credentials'),
          rlLimit: res.headers.get('x-ratelimit-limit'),
          rlRemaining: res.headers.get('x-ratelimit-remaining'),
          rlReset: res.headers.get('x-ratelimit-reset'),
          retryAfter: res.headers.get('retry-after'),
          nodeId: res.headers.get('x-node-id'),
        },
        body: text.slice(0, 300),
      };
    } catch (err) {
      return { status: 'ERR', ms: Date.now() - t0, error: String(err.message || err) };
    }
  }

  console.log('\n--- Browser CORS / rate-limit / CSP checks ---');
  // OPTIONS preflight
  cors.preflight = await rawFetch(RPC_URL, {
    method: 'OPTIONS',
    headers: {
      Origin: TEST_ORIGIN,
      'Access-Control-Request-Method': 'POST',
      'Access-Control-Request-Headers': 'content-type',
    },
  });
  await sleep(1500);
  cors.postWithOrigin = await rawFetch(RPC_URL, {
    method: 'POST',
    headers: { Origin: TEST_ORIGIN, 'Content-Type': 'application/json' },
    body: JSON.stringify({ jsonrpc: '2.0', id: 1, method: 'getGenesisHash' }),
  });
  await sleep(1800);
  cors.postWithoutOrigin = await rawFetch(RPC_URL, {
    method: 'POST',
    headers: { 'Content-Type': 'application/json' },
    body: JSON.stringify({ jsonrpc: '2.0', id: 2, method: 'getGenesisHash' }),
  });
  // Public RPC with browser Origin (expected 403)
  cors.publicRpc = await rawFetch(PUBLIC_RPC, {
    method: 'POST',
    headers: { Origin: TEST_ORIGIN, 'Content-Type': 'application/json' },
    body: JSON.stringify({ jsonrpc: '2.0', id: 3, method: 'getGenesisHash' }),
  });
  // Deliberate 3-request burst to observe rate-limit status + headers (RPC provider limit ~1 req/s).
  await sleep(2200);
  cors.rateLimitBurst = await Promise.all([1, 2, 3].map((id) => rawFetch(RPC_URL, {
    method: 'POST',
    headers: { Origin: TEST_ORIGIN, 'Content-Type': 'application/json' },
    body: JSON.stringify({ jsonrpc: '2.0', id, method: 'getSlot' }),
  })));

  // CSP connect-src check
  const indexPath = path.join(ROOT, 'docs', 'index.html');
  const indexHtml = fs.readFileSync(indexPath, 'utf8');
  const metaCsp = /<meta\b[^>]*http-equiv=["']Content-Security-Policy["'][^>]*>/i.exec(indexHtml)?.[0] || null;
  const csp = metaCsp ? (/content=(["'])([\s\S]*?)\1/i.exec(metaCsp)?.[2] ?? null) : null;
  const connectSrc = csp ? (/connect-src([^;]+)/i.exec(csp)?.[1] || '').trim().split(/\s+/) : [];
  const hostOf = (u) => { try { return new URL(u).host; } catch { return ''; } };
  const hostMatchesSource = (host, src) => {
    try {
      if (src.includes('*.')) {
        const suffix = src.slice(src.indexOf('*.') + 2);
        return host === suffix || host.endsWith(`.${suffix}`);
      }
      return host === new URL(src).host;
    } catch { return false; }
  };
  const rpcHost = hostOf(RPC_URL);
  const publicHost = hostOf(PUBLIC_RPC);
  cors.csp = {
    connectSrc,
    rpcHost,
    publicHost,
    rpcHostCovered: connectSrc.some((s) => s.startsWith('https://') && hostMatchesSource(rpcHost, s)),
    publicHostCovered: connectSrc.some((s) => s.startsWith('https://') && hostMatchesSource(publicHost, s)),
  };
  results.cors = cors;

  printTable(['Check', 'Status', 'Key headers / body'], [
    ['OPTIONS preflight (Origin)', cors.preflight.status, `ACAO=${cors.preflight.headers?.acao} methods=${cors.preflight.headers?.acam} headers=${cors.preflight.headers?.acah} creds=${cors.preflight.headers?.acac}`],
    ['POST getGenesisHash + Origin', cors.postWithOrigin.status, `ACAO=${cors.postWithOrigin.headers?.acao} body=${cors.postWithOrigin.body}`],
    ['POST getGenesisHash no Origin', cors.postWithoutOrigin.status, `ACAO=${JSON.stringify(cors.postWithoutOrigin.headers?.acao)} (empty)`],
    ['POST public mainnet RPC + Origin', cors.publicRpc.status, `ACAO=${JSON.stringify(cors.publicRpc.headers?.acao)} body=${cors.publicRpc.body?.slice(0, 160)}`],
    ...cors.rateLimitBurst.map((r, i) => [`Burst #${i + 1} POST getSlot + Origin`, r.status, `ACAO=${r.headers?.acao} limit=${r.headers?.rlLimit} remaining=${r.headers?.rlRemaining} reset=${r.headers?.rlReset} retryAfter=${r.headers?.retryAfter}`]),
    ['CSP connect-src', csp ? 'FOUND' : 'MISSING', connectSrc.join(' ')],
    ['CSP covers configured RPC host', cors.csp.rpcHostCovered ? 'YES' : 'NO', rpcHost],
    ['CSP covers public RPC host', cors.csp.publicHostCovered ? 'YES' : 'NO', publicHost],
  ]);

  if (![TEST_ORIGIN, '*'].includes(cors.postWithOrigin.headers?.acao)) issues.push(`Configured RPC ${rpcHost} did not return a browser-usable ACAO for Origin ${TEST_ORIGIN} (expected ${TEST_ORIGIN} or *, got ${JSON.stringify(cors.postWithOrigin.headers?.acao)})`);
  if (cors.publicRpc.status !== 403) warnings.push(`Public RPC returned HTTP ${cors.publicRpc.status} with browser Origin (expected 403)`);
  if (!cors.csp.rpcHostCovered) issues.push(`CSP connect-src does not cover RPC host ${rpcHost}`);
  if (/\/[A-Za-z0-9_-]{20,}$/.test(new URL(RPC_URL).pathname)) {
    warnings.push('Custom API key token path detected in public docs/deployment.json; ensure public builds use a keyless or rate-limited public RPC.');
  }

  // ---- 11. Summary of issues/warnings + recommendation ----
  console.log('\n--- Findings ---');
  console.log(`Init-code path: ${cuPerInsn?.toFixed(3)} CU/insn, render ~${fmt(renderCost)} CU | Active-gameplay path: ${activeCuPerInsn?.toFixed(3)} CU/insn, render ~${fmt(activeRenderCost)} CU | base tx overhead: ${txOverheadCu} CU | init: ${initTetrisCu} CU | createAccount: ${systemCreateCu} CU`);
  if (activeCuPerInsn != null) {
    console.log(`Active probe (5x3000 + 15000): r0 step=${fmt(activeFrameR0)} CU, r1 step=${fmt(activeFrameR1)} CU, state=${activeProbeR0.state ? `frame=${activeProbeR0.state.frameCount} LY=${activeProbeR0.state.ly}` : activeProbeR0.err}`);
  }
  if (localMinViable != null) {
    console.log(`Local Tetris reference: smallest tested maxInsns that advances the framebuffer is ${localMinViable} (5000 stalls: 0 fb changes, LY=${local.progression[5000]?.ly}).`);
  }
  console.log(`Worst-case single-frame budget with active CU/insn, +255 nonce, worst render (${fmt(worstRender)} CU), ${fmt(SAFETY_MARGIN_CU)} CU safety margin: safe maxInsns <= ${safeMaxInsns} -> rounded ${recommendedMaxInsns}`);
  if (recommended) {
    console.log(`Recommended Tetris on-chain config: framesPerTx=${recommended.framesPerTx}, maxInsns=${recommended.maxInsns}, cuLimit=${recommended.cuLimit} (worst-case batch ~${fmt(recommended.worstCaseBatchCu)} CU, headroom ~${fmt(recommended.headroom)} CU)`);
  }
  const rec = {};
  if (localMinViable != null) {
    const cfg = configuredTetrisOnchain;
    const cfgMaxInsns = cfg && !cfg.error ? cfg.maxInsns : null;
    const cfgStalls = cfgMaxInsns == null || cfgMaxInsns < localMinViable;
    if (cfgStalls) {
      if (cfg?.error) {
        warnings.push(`Could not read Tetris on-chain config from docs/app.js: ${cfg.error} (docs/gb.js needs >= ~${localMinViable} insns per stepFrame to reach VBlank).`);
      } else if (cfgMaxInsns == null) {
        warnings.push(`docs/app.js CARTRIDGES tetris onchain has no numeric maxInsns; docs/gb.js needs >= ~${localMinViable} insns per stepFrame to reach VBlank.`);
      } else {
        const stallKey = local.progression[cfgMaxInsns] != null
          ? cfgMaxInsns
          : (local.progression[5000] != null ? 5000 : Number(Object.keys(local.progression)[0]));
        const stall = local.progression[stallKey];
        warnings.push(`Tetris on-chain config (docs/app.js CARTRIDGES tetris onchain: framesPerTx=${cfg.framesPerTx ?? '?'}, maxInsns=${cfgMaxInsns}, cuLimit=${cfg.cuLimit ?? '?'}) stalls: docs/gb.js shows ${stall.fbChanges} framebuffer change(s) over 600 steps and LY=${stall.ly} (needs >= ~${localMinViable} insns per stepFrame to reach VBlank).`);
      }
    }
    rec.minViableMaxInsns = localMinViable;
    rec.configuredMaxInsns = cfgMaxInsns;
    rec.activeCuPerInsn = activeCuPerInsn;
    rec.activeRenderCost = activeRenderCost;
    rec.worstRenderCost = worstRender;
    rec.safeMaxInsns = safeMaxInsns;
    rec.recommended = recommended;
    if (cfgStalls && recommended) {
      warnings.push(`Recommend changing Tetris on-chain config to framesPerTx=1, maxInsns=${recommended.maxInsns}, cuLimit=1400000 (matches local Simulate mode 25000 insns/frame; worst-case ~${fmt(recommended.worstCaseBatchCu)} CU incl +255 nonce; 2x16540 does not fit 1.4M CU).`);
    }
    rec.twoFrame16540Fits = { withoutNonce: twoFrame16540.ok, withNonce: twoFrame16540Nonce.ok, cuWithNonce: twoFrame16540Nonce.liveBatchEstCu };
    rec.oneFrame30000Fits = { withoutNonce: oneFrame30000.ok, withNonce: oneFrame30000Nonce.ok, cuWithNonce: oneFrame30000Nonce.liveBatchEstCu };
  }
  results.recommendation = rec;

  console.log('\nIssues:');
  if (issues.length === 0) console.log('  (none)');
  for (const i of issues) console.log(`  - ${i}`);
  console.log('Warnings / observations:');
  if (warnings.length === 0) console.log('  (none)');
  for (const w of warnings) console.log(`  - ${w}`);
  console.log(`RPC stats: ${rpcStats.calls} calls, ${rpcStats.retries429} retried HTTP 429 (pacing ${PACE_MS} ms).`);
  console.log('Read-only: no sendTransaction was called.');

  if (process.env.JSON_OUT) {
    fs.writeFileSync(process.env.JSON_OUT, JSON.stringify(results, (_, v) => (typeof v === 'bigint' ? v.toString() : v), 2));
    console.log(`Wrote JSON results: ${process.env.JSON_OUT}`);
  }
  if (issues.length > 0) process.exitCode = 1;
}

main().catch((err) => {
  console.error(err);
  process.exit(1);
});
