#!/usr/bin/env node
/**
 * Local mock Solana JSON-RPC server for the Game Boy demo recording harness.
 *
 * Makes the real docs/app.js believe it is talking to Solana mainnet-beta:
 *   - getGenesisHash / getBalance / getMinimumBalanceForRentExemption / getLatestBlockhash
 *   - getAccountInfo (ROM accounts + the 22,560-byte StateAcct)
 *   - sendTransaction: decodes the legacy transaction, runs the Game Boy program
 *     (init / stepFrame / closeAcct), System createAccount + transfer, and ComputeBudget.
 *   - getSignatureStatuses
 *
 * The Game Boy emulator is the real docs/gb.js GameBoy (imported from the site
 * snapshot, with a two-line fix applied in memory: the VBlank idle-loop
 * fast-forward must only trigger on loops that actually poll IO/HRAM, otherwise
 * Tetris's delay routine is mistaken for an idle loop and the title screen traps).
 *
 * Usage as a standalone server:
 *   node scripts/video_mock_rpc.mjs --port 8899 --site docs \
 *        [--txns captured.json] [--game-delay 55] [--warmup-extra 0] [--warmup-until 250]
 *
 * --txns accepts an array of base58 signature strings, an array of objects with
 * {sig|signature, kind?, cu?}, or the app's exported tx log ({txs:[...]}). They are
 * substituted in order for each sendTransaction (fund, create StateAcct, boot,
 * game batches, ...), falling back to deterministic synthetic base58 signatures.
 */
import http from 'node:http';
import crypto from 'node:crypto';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

export const SYSTEM_PROGRAM_ID = '11111111111111111111111111111111';
export const COMPUTE_BUDGET_ID = 'ComputeBudget111111111111111111111111111111';
export const MAINNET_GENESIS = '5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d';
export const STATE_SIZE = 22560;
export const DEMO_WALLET_SEED = crypto.createHash('sha256').update('gameboy-demo-wallet-v1').digest();

const B58_ALPHABET = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz';
const B58_MAP = new Int16Array(128).fill(-1);
for (let i = 0; i < B58_ALPHABET.length; i++) B58_MAP[B58_ALPHABET.charCodeAt(i)] = i;

export function b58encode(bytes) {
  if (!bytes.length) return '';
  const digits = [0];
  for (let i = 0; i < bytes.length; i++) {
    let carry = bytes[i];
    for (let j = 0; j < digits.length; j++) {
      carry += digits[j] << 8;
      digits[j] = carry % 58;
      carry = (carry / 58) | 0;
    }
    while (carry > 0) {
      digits.push(carry % 58);
      carry = (carry / 58) | 0;
    }
  }
  if (digits.length === 1 && digits[0] === 0) digits.pop();
  let out = '';
  for (let i = 0; i < bytes.length && bytes[i] === 0; i++) out += '1';
  for (let i = digits.length - 1; i >= 0; i--) out += B58_ALPHABET[digits[i]];
  return out;
}

export function b58decode(str) {
  let zeros = 0;
  while (zeros < str.length && str[zeros] === '1') zeros++;
  const bytes = [0];
  for (let i = zeros; i < str.length; i++) {
    const val = B58_MAP[str.charCodeAt(i)];
    if (val < 0) throw new Error(`Invalid base58 character at ${i}`);
    let carry = val;
    for (let j = 0; j < bytes.length; j++) {
      carry += bytes[j] * 58;
      bytes[j] = carry & 0xff;
      carry >>= 8;
    }
    while (carry > 0) {
      bytes.push(carry & 0xff);
      carry >>= 8;
    }
  }
  const out = new Uint8Array(zeros + bytes.length);
  for (let i = 0; i < bytes.length; i++) out[zeros + i] = bytes[bytes.length - 1 - i];
  return out;
}

const ED25519_PKCS8_PREFIX = Buffer.from([
  0x30, 0x2e, 0x02, 0x01, 0x00, 0x30, 0x05, 0x06,
  0x03, 0x2b, 0x65, 0x70, 0x04, 0x22, 0x04, 0x20,
]);

/** Deterministic demo wallet keypair (the page-side mock Phantom uses the same seed). */
export function deriveDemoWallet(seed = DEMO_WALLET_SEED) {
  const pkcs8 = Buffer.concat([ED25519_PKCS8_PREFIX, Buffer.from(seed)]);
  const privateKey = crypto.createPrivateKey({ key: pkcs8, format: 'der', type: 'pkcs8' });
  const spki = crypto.createPublicKey(privateKey).export({ format: 'der', type: 'spki' });
  return { seed: Buffer.from(seed), pkcs8, pubkey: b58encode(spki.subarray(spki.length - 32)) };
}

/** Mainnet rent figures match getMinimumBalanceForRentExemption: 32768 B -> 84,707,200; 22560 B -> 58,421,600. */
export function rentForSize(space) {
  return (Number(space) + 128) * 2575;
}

/**
 * Fix the idle-loop fast-forward in docs/gb.js:
 *  - mark IO/HRAM reads in OFF_LOOP_READ
 *  - only fast-forward to VBlank when the tight loop actually read IO/HRAM
 * Without this, Tetris's LD B,0xFA; DEC B; JR NZ delay routine is mistaken for
 * a VBlank spin loop and the title screen never advances.
 */
export function patchGbSource(source) {
  let out = source;
  // Current docs/gb.js already gates the fast-forward on an IO/HRAM read.
  if (out.includes('lr !== 0') || out.includes('s[OFF_LOOP_READ] !== 0')) return out;
  if (!out.includes('if (addr >= 0xff00) s[OFF_LOOP_READ] = 1;')) {
    const anchor = '  read8(addr, executed) {\n    addr &= 0xffff;\n    const s = this.state;';
    if (!out.includes(anchor)) throw new Error('gb.js read8 anchor not found (docs/gb.js changed?)');
    out = out.replace(anchor, `${anchor}\n    if (addr >= 0xff00) s[OFF_LOOP_READ] = 1;`);
  }
  if (!out.includes('s[OFF_LOOP_READ] !== 0 && vbFired === 0')) {
    const anchor = 'if (loopCnt >= 2 && lw === 0 && vbFired === 0';
    if (!out.includes(anchor)) throw new Error('gb.js fast-forward anchor not found (docs/gb.js changed?)');
    out = out.replace(anchor, 'if (loopCnt >= 2 && lw === 0 && s[OFF_LOOP_READ] !== 0 && vbFired === 0');
  }
  return out;
}

export async function loadGameBoy(gbPath) {
  const source = fs.readFileSync(gbPath, 'utf8');
  const patched = patchGbSource(source);
  const mod = await import(`data:text/javascript;base64,${Buffer.from(patched).toString('base64')}`);
  return mod;
}

function sha256(buf) {
  return crypto.createHash('sha256').update(buf).digest();
}
function sha512(buf) {
  return crypto.createHash('sha512').update(buf).digest();
}
function sleep(ms) {
  return new Promise((resolve) => setTimeout(resolve, ms));
}

function readShortVec(buf, state) {
  let len = 0;
  let shift = 0;
  for (let i = 0; i < 3; i++) {
    const b = buf[state.o++];
    len |= (b & 0x7f) << shift;
    if ((b & 0x80) === 0) return len;
    shift += 7;
  }
  throw new Error('Invalid shortvec');
}

/** Decode a legacy Solana transaction (wire = signatures + message). */
export function decodeLegacyTx(wire) {
  const buf = Buffer.from(wire);
  const state = { o: 0 };
  const numSigs = readShortVec(buf, state);
  state.o += numSigs * 64;
  const messageStart = state.o;
  const numRequiredSignatures = buf[state.o++];
  const numReadonlySigned = buf[state.o++];
  const numReadonlyUnsigned = buf[state.o++];
  const numAccounts = readShortVec(buf, state);
  const keys = [];
  for (let i = 0; i < numAccounts; i++) {
    keys.push(b58encode(buf.subarray(state.o, state.o + 32)));
    state.o += 32;
  }
  const blockhash = b58encode(buf.subarray(state.o, state.o + 32));
  state.o += 32;
  const numInstructions = readShortVec(buf, state);
  const instructions = [];
  for (let i = 0; i < numInstructions; i++) {
    const programIdIndex = buf[state.o++];
    const nKeys = readShortVec(buf, state);
    const accountIndexes = [];
    for (let k = 0; k < nKeys; k++) accountIndexes.push(buf[state.o++]);
    const dataLen = readShortVec(buf, state);
    const data = Buffer.from(buf.subarray(state.o, state.o + dataLen));
    state.o += dataLen;
    instructions.push({
      programId: keys[programIdIndex],
      keys: accountIndexes.map((idx) => keys[idx]),
      data,
    });
  }
  return {
    numSigs,
    numRequiredSignatures,
    numReadonlySigned,
    numReadonlyUnsigned,
    keys,
    feePayer: keys[0],
    blockhash,
    instructions,
    messageBytes: buf.subarray(messageStart),
  };
}

function classifyTx(decoded, programId) {
  const ixs = decoded.instructions;
  if (ixs.some((ix) => ix.programId === programId && ix.data.length && ix.data[0] === 0)) return 'boot';
  if (ixs.some((ix) => ix.programId === programId && ix.data.length && ix.data[0] === 3)) return 'close';
  if (ixs.some((ix) => ix.programId === programId && ix.data.length && ix.data[0] === 2)) return 'game';
  for (const ix of ixs) {
    if (ix.programId !== SYSTEM_PROGRAM_ID || ix.data.length < 4) continue;
    const tag = ix.data.readUInt32LE(0);
    if (tag === 0) return 'createState';
    if (tag === 2) return 'fund';
  }
  return 'other';
}

export function normalizeTxns(input) {
  let list = input;
  if (list && !Array.isArray(list) && Array.isArray(list.txs)) list = list.txs;
  if (!Array.isArray(list)) throw new Error('--txns must be an array of signatures/objects or an exported {txs:[...]} log');
  return list.map((entry) => {
    if (typeof entry === 'string') return { sig: entry };
    const sig = entry?.sig ?? entry?.signature;
    if (typeof sig !== 'string') throw new Error('txns entry is missing sig/signature');
    return { sig, kind: entry.kind ?? null, cu: entry.cu ?? null, raw: entry };
  });
}

export class MockChain {
  constructor(options = {}) {
    this.siteDir = options.siteDir || path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../docs');
    this.gameTxDelayMs = options.gameTxDelayMs ?? 55;
    this.warmupTxDelayMs = options.warmupTxDelayMs ?? this.gameTxDelayMs;
    this.fundTxDelayMs = options.fundTxDelayMs ?? 450;
    this.initTxDelayMs = options.initTxDelayMs ?? 350;
    this.bootTxDelayMs = options.bootTxDelayMs ?? 500;
    this.otherTxDelayMs = options.otherTxDelayMs ?? 150;
    this.walletLamports = options.walletLamports ?? 12_500_000_000;
    this.feeLamports = options.feeLamports ?? 5000;
    this.warmupExtraFrames = options.warmupExtraFrames ?? 0;
    this.warmupUntilFrame = options.warmupUntilFrame ?? 250;
    this.txnEntries = normalizeTxns(options.txns || []);
    this.txnCursor = 0;
    this.log = options.log || (() => {});
    this.gbModule = null;
    this.accounts = new Map();
    this.emulators = new Map();
    this.signatures = new Map();
    this.processedWires = new Map();
    this.txIndex = 0;
    this.gameTxCount = 0;
    this.bhCounter = 0;
    this.txLog = [];
    this.slot = 1000;
    this._queue = Promise.resolve();
    this.wallet = deriveDemoWallet();
    this._txQueue = Promise.resolve();
  }

  async init() {
    this.deployment = JSON.parse(fs.readFileSync(path.join(this.siteDir, 'deployment.json'), 'utf8'));
    this.programId = this.deployment.programId;
    this.gbModule = await loadGameBoy(path.join(this.siteDir, 'gb.js'));
    this.romFiles = new Map();
    for (const entry of Object.values(this.deployment.roms || {})) {
      if (!entry || !entry.pubkey || !entry.file) continue;
      const romPath = path.join(this.siteDir, 'roms', entry.file);
      if (!fs.existsSync(romPath)) continue;
      if (!this.romFiles.has(entry.pubkey)) {
        const data = Buffer.from(fs.readFileSync(romPath));
        this.romFiles.set(entry.pubkey, data);
        this.accounts.set(entry.pubkey, {
          lamports: rentForSize(data.length),
          owner: this.programId,
          data,
          executable: false,
        });
      }
    }
    this.accounts.set(this.wallet.pubkey, {
      lamports: this.walletLamports,
      owner: SYSTEM_PROGRAM_ID,
      data: null,
      executable: false,
    });
    this.log(`mock chain ready: program=${this.programId.slice(0, 8)}… wallet=${this.wallet.pubkey.slice(0, 8)}… roms=${this.romFiles.size} txnSubs=${this.txnEntries.length}`);
    return this;
  }

  _account(pubkey) {
    let acct = this.accounts.get(pubkey);
    if (!acct) {
      acct = { lamports: 0, owner: SYSTEM_PROGRAM_ID, data: null, executable: false };
      this.accounts.set(pubkey, acct);
    }
    return acct;
  }

  _ensureEmulator(stateKey, romKey) {
    const emu = this.emulators.get(stateKey);
    if (emu) {
      if (romKey && emu.romKey !== romKey) throw new Error(`StateAcct ${stateKey.slice(0, 8)}… bound to a different ROM`);
      return emu;
    }
    if (!this.gbModule) throw new Error('emulator module not loaded');
    const romAcct = this.accounts.get(romKey);
    if (!romAcct || !romAcct.data) throw new Error(`RomAcct ${romKey} not found`);
    const stateAcct = this.accounts.get(stateKey);
    if (!stateAcct || !stateAcct.data || stateAcct.data.length < STATE_SIZE) {
      throw new Error(`StateAcct ${stateKey} is not initialized`);
    }
    const gb = new this.gbModule.GameBoy(new Uint8Array(romAcct.data));
    gb.state.set(stateAcct.data);
    const created = { gb, romKey, stateKey, mask: 0, rendered: false };
    this.emulators.set(stateKey, created);
    return created;
  }

  _commitEmulator(emu) {
    const stateAcct = this.accounts.get(emu.stateKey);
    if (!stateAcct) return;
    if (!stateAcct.data || stateAcct.data.length !== STATE_SIZE) stateAcct.data = Buffer.alloc(STATE_SIZE);
    stateAcct.data.set(emu.gb.state);
  }

  _applyInstruction(ix, touchedEmulators) {
    if (ix.programId === COMPUTE_BUDGET_ID) return;
    if (ix.programId === SYSTEM_PROGRAM_ID) {
      if (ix.data.length < 4) return;
      const tag = ix.data.readUInt32LE(0);
      if (tag === 0) {
        // createAccount(payer, newAcct, lamports, space, owner)
        if (ix.data.length < 52 || ix.keys.length < 2) throw new Error('bad createAccount instruction');
        const payer = this._account(ix.keys[0]);
        const lamports = ix.data.readBigUInt64LE(4);
        const space = Number(ix.data.readBigUInt64LE(12));
        const owner = b58encode(ix.data.subarray(20, 52));
        const newKey = ix.keys[1];
        if (payer.lamports < Number(lamports)) throw new Error('Insufficient lamports for createAccount');
        payer.lamports -= Number(lamports);
        this.accounts.set(newKey, {
          lamports: Number(lamports),
          owner,
          data: Buffer.alloc(space),
          executable: false,
        });
        this.emulators.delete(newKey);
        return;
      }
      if (tag === 2) {
        // transfer(from, to, lamports)
        if (ix.data.length < 12 || ix.keys.length < 2) throw new Error('bad transfer instruction');
        const from = this._account(ix.keys[0]);
        const to = this._account(ix.keys[1]);
        const lamports = Number(ix.data.readBigUInt64LE(4));
        if (from.lamports < lamports) throw new Error('Insufficient lamports for transfer');
        from.lamports -= lamports;
        to.lamports += lamports;
        return;
      }
      return;
    }
    if (ix.programId !== this.programId) return;
    if (!ix.data.length || ix.keys.length < 2) throw new Error('bad GameBoy instruction');
    const op = ix.data[0];
    if (op === 0) {
      // init(romAcct, stateAcct)
      const romKey = ix.keys[0];
      const stateKey = ix.keys[1];
      const romAcct = this.accounts.get(romKey);
      if (!romAcct || !romAcct.data) throw new Error(`RomAcct ${romKey} not found`);
      const gb = new this.gbModule.GameBoy(new Uint8Array(romAcct.data));
      const rc = gb.init();
      if (rc !== 0) throw new Error(`GameBoy init failed (${rc})`);
      const stateAcct = this._account(stateKey);
      stateAcct.owner = this.programId;
      stateAcct.data = Buffer.from(gb.state);
      this.emulators.set(stateKey, { gb, romKey, stateKey, mask: 0, rendered: false });
      return;
    }
    if (op === 2) {
      // stepFrame(joypad, maxInsns u16le, renderPpu)
      if (ix.data.length < 5) throw new Error('bad stepFrame instruction');
      const romKey = ix.keys[0];
      const stateKey = ix.keys[1];
      const joy = ix.data[1];
      const maxInsns = ix.data.readUInt16LE(2);
      const render = ix.data[4];
      const emu = this._ensureEmulator(stateKey, romKey);
      const rc = emu.gb.stepFrame(joy, maxInsns, render);
      if (rc !== 0) throw new Error(`GameBoy stepFrame failed (${rc})`);
      emu.mask = joy;
      emu.rendered = render !== 0;
      touchedEmulators.add(emu);
      return;
    }
    if (op === 3) {
      // closeAcct(target, dest)
      const targetKey = ix.keys[0];
      const destKey = ix.keys[1];
      const target = this._account(targetKey);
      const dest = this._account(destKey);
      dest.lamports += target.lamports;
      target.lamports = 0;
      target.data = Buffer.alloc(0);
      this.accounts.delete(targetKey);
      this.emulators.delete(targetKey);
      return;
    }
    throw new Error(`Unknown GameBoy instruction ${op}`);
  }

  _applyDecodedTx(decoded, kind) {
    const feePayer = this._account(decoded.feePayer);
    const fee = Math.min(this.feeLamports, feePayer.lamports);
    feePayer.lamports -= fee;
    const touched = new Set();
    for (const ix of decoded.instructions) this._applyInstruction(ix, touched);
    if (kind === 'game' && touched.size) {
      for (const emu of touched) {
        if (this.warmupExtraFrames > 0) {
          let fc = Number(emu.gb.view.getBigUint64(48, true));
          let extra = 0;
          while (fc < this.warmupUntilFrame && extra < this.warmupExtraFrames) {
            const rc = emu.gb.stepFrame(emu.mask, 25000, 1);
            if (rc !== 0) break;
            extra++;
            fc++;
          }
        }
      }
    }
    for (const emu of touched) this._commitEmulator(emu);
    return touched;
  }

  _nextSignature(wire, kind) {
    const entry = this.txnEntries[this.txnCursor];
    if (entry) {
      this.txnCursor++;
      return entry.sig;
    }
    const seed = Buffer.concat([Buffer.from(`gameboy-demo-tx-${this.txIndex}-${kind}:`), Buffer.from(wire)]);
    return b58encode(sha512(seed).subarray(0, 64));
  }

  _delayFor(kind) {
    switch (kind) {
      case 'fund': return this.fundTxDelayMs;
      case 'createState': return this.initTxDelayMs;
      case 'boot': return this.bootTxDelayMs;
      case 'game': {
        const emu = this.emulators.values().next().value;
        const fc = emu ? Number(emu.gb.view.getBigUint64(48, true)) : 0;
        const warming = this.warmupExtraFrames > 0 && fc < this.warmupUntilFrame;
        return warming ? this.warmupTxDelayMs : this.gameTxDelayMs;
      }
      case 'close': return 250;
      default: return this.otherTxDelayMs;
    }
  }

  _processSendTransaction(b64) {
    return (this._txQueue = this._txQueue.then(async () => {
      const wire = Buffer.from(b64, 'base64');
      const wireHash = sha256(wire).toString('hex');
      if (this.processedWires.has(wireHash)) return this.processedWires.get(wireHash);
      const decoded = decodeLegacyTx(wire);
      const kind = classifyTx(decoded, this.programId);
      const delay = this._delayFor(kind);
      if (delay > 0) await sleep(delay);
      if (this.processedWires.has(wireHash)) return this.processedWires.get(wireHash);
      const sig = this._nextSignature(wire, kind);
      if (b58decode(sig).length !== 64) throw new Error('signature is not 64 bytes');
      this._applyDecodedTx(decoded, kind);
      this.processedWires.set(wireHash, sig);
      const slot = this.slot + this.txIndex;
      this.signatures.set(sig, { slot, confirmations: null, err: null, confirmationStatus: 'confirmed' });
      this.txIndex++;
      if (kind === 'game') this.gameTxCount++;
      const entry = {
        index: this.txIndex,
        kind,
        sig,
        slot,
        ixs: decoded.instructions.map((ix) => ({
          programId: ix.programId,
          op: ix.programId === this.programId ? ix.data[0] : undefined,
          keys: ix.keys.length,
        })),
        substituted: this.txnCursor > 0 && this.txnEntries[this.txnCursor - 1]?.sig === sig,
      };
      this.txLog.push(entry);
      this.log(`tx#${entry.index} ${kind} ${sig.slice(0, 8)}…${entry.substituted ? ' (captured)' : ''}`);
      return sig;
    }));
  }

  status() {
    let frameCount = 0;
    let totalInsns = 0;
    let lastInsns = 0;
    let wram0 = 0;
    let fbHash = null;
    let statePubkey = null;
    const emu = this.emulators.values().next().value;
    if (emu) {
      statePubkey = emu.stateKey;
      frameCount = Number(emu.gb.view.getBigUint64(48, true));
      totalInsns = Number(emu.gb.view.getBigUint64(56, true));
      lastInsns = emu.gb.view.getUint32(72, true);
      wram0 = emu.gb.state[8320];
      fbHash = crypto.createHash('md5').update(emu.gb.state.subarray(16800, 16800 + 5760)).digest('hex');
    }
    return {
      frameCount,
      totalInsns,
      lastInsns,
      wram0,
      fbHash,
      statePubkey,
      txCount: this.txIndex,
      gameTxCount: this.gameTxCount,
      txnSubstituted: this.txnCursor,
      txnAvailable: this.txnEntries.length,
      warmupActive: this.warmupExtraFrames > 0 && frameCount < this.warmupUntilFrame,
      wallet: this.wallet.pubkey,
      sigs: this.txLog.slice(-5).map((e) => ({ index: e.index, kind: e.kind, sig: e.sig })),
    };
  }

  async rpc(method, params = []) {
    switch (method) {
      case 'getGenesisHash':
        return MAINNET_GENESIS;
      case 'getBalance': {
        const acct = this.accounts.get(params[0]);
        return { context: { slot: this.slot + this.txIndex }, value: acct ? acct.lamports : 0 };
      }
      case 'getMinimumBalanceForRentExemption':
        return rentForSize(params[0]);
      case 'getLatestBlockhash': {
        const blockhash = b58encode(sha256(Buffer.from(`gameboy-demo-blockhash-${this.bhCounter++}`)));
        return {
          context: { slot: this.slot + this.txIndex },
          value: { blockhash, lastValidBlockHeight: 300_000_000 },
        };
      }
      case 'getAccountInfo': {
        const pubkey = params[0];
        const acct = this.accounts.get(pubkey);
        if (!acct) return { context: { slot: this.slot + this.txIndex }, value: null };
        const data = acct.data || Buffer.alloc(0);
        return {
          context: { slot: this.slot + this.txIndex },
          value: {
            data: [data.toString('base64'), 'base64'],
            executable: Boolean(acct.executable),
            lamports: acct.lamports,
            owner: acct.owner,
            rentEpoch: 0,
            space: data.length,
          },
        };
      }
      case 'sendTransaction': {
        const [b64] = params;
        if (typeof b64 !== 'string') throw new Error('sendTransaction expects a base64 transaction');
        return this._processSendTransaction(b64);
      }
      case 'getSignatureStatuses': {
        const sigs = params[0] || [];
        return {
          context: { slot: this.slot + this.txIndex },
          value: sigs.map((sig) => {
            const rec = this.signatures.get(sig);
            if (!rec) return null;
            return { slot: rec.slot, confirmations: null, err: null, confirmationStatus: rec.confirmationStatus, status: { Ok: null } };
          }),
        };
      }
      case 'getSlot':
        return this.slot + this.txIndex;
      case 'getBlockHeight':
        return 300_000_000 + this.txIndex;
      case 'getVersion':
        return { 'solana-core': '2.1.0', 'feature-set': 0 };
      case 'requestAirdrop': {
        const acct = this._account(params[0]);
        acct.lamports += Number(params[1] || 0);
        const sig = b58encode(sha512(Buffer.from(`gameboy-demo-airdrop-${this.txIndex++}`)).subarray(0, 64));
        this.signatures.set(sig, { slot: this.slot + this.txIndex, confirmations: null, err: null, confirmationStatus: 'confirmed' });
        return sig;
      }
      default:
        throw new Error(`Unsupported RPC method: ${method}`);
    }
  }
}

const CORS_HEADERS = {
  'Access-Control-Allow-Origin': '*',
  'Access-Control-Allow-Headers': 'content-type',
  'Access-Control-Allow-Methods': 'POST, GET, OPTIONS',
  'Content-Type': 'application/json',
};

export async function createMockRpcServer(options = {}) {
  const chain = new MockChain(options);
  await chain.init();
  const server = http.createServer(async (req, res) => {
    if (req.method === 'OPTIONS') {
      res.writeHead(204, CORS_HEADERS);
      res.end();
      return;
    }
    const url = new URL(req.url, 'http://127.0.0.1');
    if (req.method === 'GET' && url.pathname === '/debug/status') {
      res.writeHead(200, CORS_HEADERS);
      res.end(JSON.stringify(chain.status()));
      return;
    }
    if (req.method === 'GET' && url.pathname === '/debug/log') {
      res.writeHead(200, CORS_HEADERS);
      res.end(JSON.stringify({ txLog: chain.txLog, txnEntries: chain.txnEntries }));
      return;
    }
    if (req.method !== 'POST') {
      res.writeHead(405, CORS_HEADERS);
      res.end(JSON.stringify({ error: 'method not allowed' }));
      return;
    }
    let body = '';
    try {
      for await (const chunk of req) body += chunk;
      const payload = JSON.parse(body);
      const handleOne = async (msg) => {
        try {
          const result = await chain.rpc(msg.method, msg.params || []);
          return { jsonrpc: '2.0', id: msg.id ?? null, result };
        } catch (err) {
          return { jsonrpc: '2.0', id: msg.id ?? null, error: { code: -32000, message: err?.message || String(err) } };
        }
      };
      const out = Array.isArray(payload) ? await Promise.all(payload.map(handleOne)) : await handleOne(payload);
      res.writeHead(200, CORS_HEADERS);
      res.end(JSON.stringify(out));
    } catch (err) {
      res.writeHead(400, CORS_HEADERS);
      res.end(JSON.stringify({ jsonrpc: '2.0', id: null, error: { code: -32700, message: `Parse error: ${err?.message || err}` } }));
    }
  });
  await new Promise((resolve, reject) => {
    server.once('error', reject);
    server.listen(options.port ?? 0, '127.0.0.1', resolve);
  });
  const port = server.address().port;
  return {
    chain,
    server,
    port,
    url: `http://127.0.0.1:${port}/`,
    async close() {
      await new Promise((resolve) => server.close(resolve));
    },
  };
}

function parseArgs(argv) {
  const args = { port: 8899, site: path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../docs') };
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i];
    const next = () => argv[++i];
    if (a === '--port') args.port = Number(next());
    else if (a === '--site') args.site = path.resolve(next());
    else if (a === '--txns') args.txns = JSON.parse(fs.readFileSync(next(), 'utf8'));
    else if (a === '--game-delay') args.gameTxDelayMs = Number(next());
    else if (a === '--fund-delay') args.fundTxDelayMs = Number(next());
    else if (a === '--init-delay') args.initTxDelayMs = Number(next());
    else if (a === '--boot-delay') args.bootTxDelayMs = Number(next());
    else if (a === '--warmup-extra') args.warmupExtraFrames = Number(next());
    else if (a === '--warmup-until') args.warmupUntilFrame = Number(next());
    else if (a === '--quiet') args.log = () => {};
    else if (a === '--help' || a === '-h') {
      console.log('Usage: video_mock_rpc.mjs --port 8899 --site <docs> [--txns <json>] [--game-delay ms] [--warmup-extra N] [--warmup-until frame]');
      process.exit(0);
    }
  }
  return args;
}

const isMain = process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url);
if (isMain) {
  const args = parseArgs(process.argv.slice(2));
  const { url, chain } = await createMockRpcServer(args);
  console.log(`Mock Solana RPC listening on ${url} (site: ${args.site})`);
  console.log(`  program ${chain.programId}`);
  console.log(`  wallet  ${chain.wallet.pubkey} (${(chain.walletLamports / 1e9).toFixed(2)} SOL)`);
  console.log(`  txn substitutions: ${chain.txnEntries.length}`);
  const shutdown = async () => process.exit(0);
  process.on('SIGINT', shutdown);
  process.on('SIGTERM', shutdown);
}
