#!/usr/bin/env node
// End-to-end executable test for the Cloudflare Pages Functions + D1 arcade backend.
//
// Uses Node's built-in node:sqlite DatabaseSync wrapped in an exact D1-compatible
// adapter, a deterministic mock Solana JSON-RPC (verifies real Ed25519 signatures on
// every game tx and executes the 3-account Init/StepFrame ABI against 8,192 B compact
// Zero-RLE StateAccts and 22,560 B full StateAccts), and calls the actual
// functions/api/*.js handlers.
//
// Run: node tests/test_arcade_api.mjs

import { DatabaseSync } from 'node:sqlite';
import { readFileSync, readdirSync } from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import crypto from 'node:crypto';

import {
  b58encode,
  b58decode,
  toBase64,
  fromBase64,
  concatBytes,
  u32le,
  u64le,
  keypairFromSeed,
  verifyEd25519,
  signLegacyTx,
  transferSolIx,
  parseTetrisMetrics,
  parseHopperMetrics,
  parseStateAccount,
  TETRIS_OFFSETS,
  HOPPER_OFFSETS,
  DEFAULT_TETRIS_ROM_PUBKEY as TETRIS_ROM_PUBKEY,
  DEFAULT_HOPPER_ROM_PUBKEY as HOPPER_ROM_PUBKEY,
  DEFAULT_PROGRAM_ID,
  DEFAULT_SIGNER_ROM_PUBKEY,
  DEFAULT_RPC_URL,
  LAMPORTS_PER_TX_CREDIT,
  FREE_ATTEMPT_MAX_TXS,
  STATE_SIZE,
  SolanaRpc,
  COMPACT_STATE_SIZE,
  OFF_FB,
  OFF_ROM_PUBKEY,
  OFF_FRAME_COUNT,
  OFF_TOTAL_INSNS,
  OFF_LAST_INSNS,
  OFF_LAST_HALT_FF,
  OFF_INITIALIZED,
  OFF_WRAM,
  unpackStateBytes,
  resolveConfig,
  JITO_TIP_ACCOUNTS,
  TETRIS_TITLE_FRAME265_SHA256,
} from '../functions/_lib/solana.js';
import { packCompactState, GameBoy } from '../docs/gb.js';

import { onRequestGet as statusGet } from '../functions/api/status.js';
import { onRequestPost as registerWalletPost } from '../functions/api/register-wallet.js';
import { onRequestPost as checkTopupPost } from '../functions/api/check-topup.js';
import { onRequestPost as bootPost } from '../functions/api/boot.js';
import { onRequestPost as stepPost } from '../functions/api/step.js';
import { onRequestPost as releasePost } from '../functions/api/release.js';
import { onRequestGet as leaderboardGet } from '../functions/api/leaderboard.js';

import {
  WALLET_LINKED_ERROR,
  FREE_CLAIMED_IP_ERROR,
  FREE_ATTEMPT_OVER_ERROR,
  POOL_BUSY_ERROR,
  NAME_REQUIRED_ERROR,
  TETRIS_ONLY_ERROR,
  DEAD_TAB_TTL_SEC,
  prewarmSlotToTitleScreen,
} from '../functions/_lib/arcade.js';

const HERE = path.dirname(fileURLToPath(import.meta.url));
const MIGRATION_PATH = path.resolve(HERE, '../migrations/0001_arcade.sql');
const MIGRATION_PATH_2 = path.resolve(HERE, '../migrations/0002_bit_hopper.sql');
const TETRIS_ROM_BYTES = new Uint8Array(readFileSync(path.resolve(HERE, '../docs/roms/gb_tetris.gb')));
const HOPPER_ROM_BYTES = new Uint8Array(readFileSync(path.resolve(HERE, '../docs/roms/gb_hopper.gb')));

const COMPUTE_BUDGET = 'ComputeBudget111111111111111111111111111111';
const SYSTEM_PROGRAM = '11111111111111111111111111111111';
// b58encode(32 zero bytes) emits 33 '1's, which is how parseLegacyWire decodes the system program key.
const SYSTEM_PROGRAM_PARSED = b58encode(new Uint8Array(32));
const isSystemProgram = (id) => id === SYSTEM_PROGRAM || id === SYSTEM_PROGRAM_PARSED;
const BLOCKHASH = b58encode(Uint8Array.from({ length: 32 }, (_, i) => (i * 13 + 7) & 0xff));

const TOKEN_A = 'a'.repeat(64);
const TOKEN_B = 'b'.repeat(64);
const TOKEN_C = 'c'.repeat(64);
const IP_A = '203.0.113.10';
const IP_B = '203.0.113.11';
const IP_C = '203.0.113.12';

// ---------------------------------------------------------------------------
// Assertion harness (raw pass/fail counts, never throws out of a section)
// ---------------------------------------------------------------------------
let passed = 0;
let failed = 0;
const failures = [];

function check(cond, msg) {
  if (cond) {
    passed++;
  } else {
    failed++;
    failures.push(msg);
    console.error(`FAIL: ${msg}`);
  }
}

function eq(actual, expected, msg) {
  const ok = Object.is(actual, expected);
  check(ok, `${msg} (got ${JSON.stringify(actual)}, expected ${JSON.stringify(expected)})`);
}

function deepEq(actual, expected, msg) {
  const ok = JSON.stringify(actual) === JSON.stringify(expected);
  check(ok, `${msg} (got ${JSON.stringify(actual)}, expected ${JSON.stringify(expected)})`);
}

function throwsLike(fn, re, msg) {
  let threw = false;
  let text = '';
  try {
    fn();
  } catch (err) {
    threw = true;
    text = String(err && err.message ? err.message : err);
  }
  check(threw && re.test(text), `${msg} (threw=${threw}, message=${text})`);
}

async function section(name, fn) {
  try {
    await fn();
  } catch (err) {
    failed++;
    const detail = err && err.stack ? err.stack : String(err);
    failures.push(`${name} threw: ${detail}`);
    console.error(`FAIL [${name}] threw: ${detail}`);
  }
}

// ---------------------------------------------------------------------------
// D1-compatible adapter around node:sqlite DatabaseSync
// ---------------------------------------------------------------------------
function normalizeParam(p) {
  if (p === undefined) throw new Error('D1 bind: undefined parameter');
  if (typeof p === 'boolean') throw new Error('D1 bind: raw boolean parameter rejected by SQLite/D1; pass 0 or 1');
  return p;
}

class D1Statement {
  constructor(sqlite, sql, params = []) {
    this.sqlite = sqlite;
    this.sql = sql;
    this.params = params;
  }

  bind(...params) {
    return new D1Statement(this.sqlite, this.sql, params.map(normalizeParam));
  }

  _runRaw() {
    const res = this.sqlite.prepare(this.sql).run(...this.params);
    return {
      success: true,
      results: [],
      meta: {
        changes: Number(res.changes),
        last_row_id: Number(res.lastInsertRowid),
        duration: 0,
        served_by: 'test-sqlite',
      },
    };
  }

  async first(colName) {
    const row = this.sqlite.prepare(this.sql).get(...this.params);
    if (row === undefined || row === null) return null;
    const plain = { ...row };
    return colName !== undefined ? (plain[colName] ?? null) : plain;
  }

  async all() {
    const rows = this.sqlite.prepare(this.sql).all(...this.params);
    return {
      success: true,
      results: rows.map((r) => ({ ...r })),
      meta: { duration: 0, changes: 0, last_row_id: 0, served_by: 'test-sqlite' },
    };
  }

  async run() {
    return this._runRaw();
  }
}

class D1Database {
  constructor(sqlite) {
    this.sqlite = sqlite;
  }

  prepare(sql) {
    return new D1Statement(this.sqlite, sql);
  }

  async batch(statements) {
    this.sqlite.exec('BEGIN IMMEDIATE');
    try {
      const out = [];
      for (const stmt of statements) out.push(stmt._runRaw());
      this.sqlite.exec('COMMIT');
      return out;
    } catch (err) {
      try {
        this.sqlite.exec('ROLLBACK');
      } catch {
        // ignore rollback failure
      }
      throw err;
    }
  }

  async exec(sql) {
    this.sqlite.exec(sql);
    return { count: 0, duration: 0 };
  }
}

// ---------------------------------------------------------------------------
// Legacy wire parser (used by the mock RPC to execute + verify real txs)
// ---------------------------------------------------------------------------
function readShortVec(bytes, offset) {
  let value = 0;
  let shift = 0;
  let pos = offset;
  while (true) {
    const b = bytes[pos++];
    value |= (b & 0x7f) << shift;
    if ((b & 0x80) === 0) break;
    shift += 7;
  }
  return { value, next: pos };
}

function parseLegacyWire(wire) {
  let off = 0;
  const sigCountRes = readShortVec(wire, off);
  off = sigCountRes.next;
  const signatures = [];
  for (let i = 0; i < sigCountRes.value; i++) {
    signatures.push(wire.subarray(off, off + 64));
    off += 64;
  }
  const messageBytes = wire.subarray(off);
  let m = 0;
  const numRequiredSignatures = messageBytes[m++];
  const numReadonlySigned = messageBytes[m++];
  const numReadonlyUnsigned = messageBytes[m++];
  const acctCountRes = readShortVec(messageBytes, m);
  m = acctCountRes.next;
  const accountKeys = [];
  for (let i = 0; i < acctCountRes.value; i++) {
    accountKeys.push(b58encode(messageBytes.subarray(m, m + 32)));
    m += 32;
  }
  const recentBlockhash = b58encode(messageBytes.subarray(m, m + 32));
  m += 32;
  const ixCountRes = readShortVec(messageBytes, m);
  m = ixCountRes.next;
  const accountCount = accountKeys.length;
  const isSigner = (idx) => idx < numRequiredSignatures;
  const isWritable = (idx) => (
    idx < numRequiredSignatures - numReadonlySigned
    || (idx >= numRequiredSignatures && idx < accountCount - numReadonlyUnsigned)
  );
  const instructions = [];
  for (let i = 0; i < ixCountRes.value; i++) {
    const programIdIndex = messageBytes[m++];
    const keyCountRes = readShortVec(messageBytes, m);
    m = keyCountRes.next;
    const keyIdxs = [...messageBytes.subarray(m, m + keyCountRes.value)];
    m += keyCountRes.value;
    const dataLenRes = readShortVec(messageBytes, m);
    m = dataLenRes.next;
    const data = new Uint8Array(messageBytes.subarray(m, m + dataLenRes.value));
    m += dataLenRes.value;
    instructions.push({
      programIdIndex,
      programId: accountKeys[programIdIndex],
      keys: keyIdxs.map((idx) => ({
        index: idx,
        pubkey: accountKeys[idx],
        isSigner: isSigner(idx),
        isWritable: isWritable(idx),
      })),
      data,
    });
  }
  return {
    signatures,
    messageBytes,
    recentBlockhash,
    header: { numRequiredSignatures, numReadonlySigned, numReadonlyUnsigned },
    accountKeys,
    instructions,
  };
}

function readU32LE(bytes, off = 0) {
  return (bytes[off] | (bytes[off + 1] << 8) | (bytes[off + 2] << 16) | (bytes[off + 3] << 24)) >>> 0;
}

// ---------------------------------------------------------------------------
// Mock Solana JSON-RPC
// ---------------------------------------------------------------------------
class MockRpcError extends Error {
  constructor(code, message, data = null) {
    super(message);
    this.rpcCode = code;
    this.rpcData = data;
  }
}

class MockSolanaRpc {
  constructor({ sponsorPubkey, programId, tetrisRomPubkey, signerRomPubkey, stateSize = COMPACT_STATE_SIZE }) {
    this.sponsorPubkey = sponsorPubkey;
    this.programId = programId;
    this.tetrisRomPubkey = tetrisRomPubkey;
    this.signerRomPubkey = signerRomPubkey;
    this.stateSize = stateSize;
    this.accounts = new Map();
    this.accounts.set(sponsorPubkey, { owner: SYSTEM_PROGRAM, lamports: 50_000_000_000, data: new Uint8Array(0) });
    this.txs = new Map();
    this.signatures = []; // newest first, getSignaturesForAddress shape
    this.sentTxs = []; // parsed game txs accepted by sendTransaction
    this.sendCalls = []; // { opts, signature }
    this.slot = 1;
    this.fakeSigCounter = 0;
    this.onStep = null;
    this.onSend = null;
    this.sendAttempts = 0;
    this.failNextSend = null;
    this.txFetchCount = 0;
    this.sigFetchCount = 0;
    this.txVersionSeen = [];
    this.rejectTxVersion1 = false;
    this.realRom = null;
    this.realRoms = new Map();
    this.jitoCalls = [];
    this.jitoHttpStatus = 200;
    this.blockhashCalls = 0;
  }

  addRomAccount(pubkey) {
    this.accounts.set(pubkey, { owner: 'RomAcct1111111111111111111111111111111111', lamports: 84_707_200, data: new Uint8Array(32768) });
  }

  balanceOf(pubkey) {
    const acct = this.accounts.get(pubkey);
    return acct ? acct.lamports : 0;
  }

  fakeSig(label) {
    this.fakeSigCounter++;
    return b58encode(new Uint8Array(crypto.createHash('sha512').update(`${label}:${this.fakeSigCounter}`).digest()));
  }

  recordTx({
    signature,
    parsed = null,
    accountKeysOverride = null,
    preBalances,
    postBalances,
    fee,
    metaErr = null,
    sigErr = undefined,
    blockTime,
    accountKeyFormat = 'strings',
    loadedAddresses = null,
  }) {
    const keys = parsed ? parsed.accountKeys : accountKeysOverride;
    const msgKeys = accountKeyFormat === 'objects'
      ? keys.map((pk, i) => ({
        pubkey: pk,
        signer: parsed ? i < parsed.header.numRequiredSignatures : i === 0,
        writable: parsed ? true : i === 0,
        source: 'transaction',
      }))
      : keys.slice();
    const record = {
      slot: this.slot++,
      blockTime,
      version: loadedAddresses ? 0 : 'legacy',
      meta: {
        err: metaErr,
        fee,
        preBalances,
        postBalances,
        innerInstructions: [],
        logMessages: [],
        loadedAddresses: loadedAddresses || { writable: [], readonly: [] },
      },
      transaction: {
        signatures: [signature],
        message: {
          accountKeys: msgKeys,
          header: parsed ? parsed.header : { numRequiredSignatures: 1, numReadonlySigned: 0, numReadonlyUnsigned: 1 },
          recentBlockhash: BLOCKHASH,
          instructions: [],
        },
      },
    };
    this.txs.set(signature, record);
    this.signatures.unshift({
      signature,
      slot: record.slot,
      err: sigErr === undefined ? metaErr : sigErr,
      memo: null,
      blockTime,
      confirmationStatus: 'confirmed',
    });
    return record;
  }

  /**
   * Add a top-up transaction sending lamports from `senderKp` to the sponsor.
   * variant:
   *   'strings' / 'objects' -> real signed legacy transfer, accountKeys as strings or objects
   *   'loaded'              -> v0-style tx where sender is in meta.loadedAddresses.writable
   */
  async addDeposit(senderKp, lamportsToSponsor, {
    fee = 5000,
    blockTime = Math.floor(Date.now() / 1000),
    variant = 'strings',
    metaErr = null,
    sigErr = undefined,
    sponsorGain = lamportsToSponsor,
    label = 'deposit',
  } = {}) {
    const sponsorPre = this.balanceOf(this.sponsorPubkey);
    if (variant === 'loaded') {
      const signature = this.fakeSig(label);
      const senderPre = 300_000_000;
      const keys = [this.sponsorPubkey, SYSTEM_PROGRAM];
      const pre = [sponsorPre, 0, senderPre];
      const post = [sponsorPre + sponsorGain, 0, senderPre - sponsorGain - fee];
      if (metaErr === null) this.accounts.get(this.sponsorPubkey).lamports += sponsorGain;
      const record = this.recordTx({
        signature,
        parsed: null,
        accountKeysOverride: keys,
        preBalances: pre,
        postBalances: post,
        fee,
        metaErr,
        sigErr,
        blockTime,
        loadedAddresses: { writable: [senderKp.pubkey], readonly: [] },
      });
      return { signature, record };
    }
    const signed = await signLegacyTx(senderKp, BLOCKHASH, [
      transferSolIx(senderKp.pubkey, this.sponsorPubkey, lamportsToSponsor),
    ]);
    const parsed = parseLegacyWire(signed.wire);
    const signature = signed.signature;
    const senderPre = 300_000_000;
    const pre = parsed.accountKeys.map((pk) => (pk === senderKp.pubkey ? senderPre : this.balanceOf(pk)));
    const post = parsed.accountKeys.map((pk) => (pk === senderKp.pubkey ? senderPre : this.balanceOf(pk)));
    const senderIdx = parsed.accountKeys.indexOf(senderKp.pubkey);
    const sponsorIdx = parsed.accountKeys.indexOf(this.sponsorPubkey);
    if (metaErr === null) {
      post[senderIdx] = senderPre - lamportsToSponsor - fee;
      post[sponsorIdx] = sponsorPre + sponsorGain;
      this.accounts.get(this.sponsorPubkey).lamports += sponsorGain;
    } else {
      post[senderIdx] = senderPre - fee;
      post[sponsorIdx] = sponsorPre;
    }
    const record = this.recordTx({
      signature,
      parsed,
      preBalances: pre,
      postBalances: post,
      fee,
      metaErr,
      sigErr,
      blockTime,
      accountKeyFormat: variant === 'objects' ? 'objects' : 'strings',
    });
    return { signature, record };
  }

  async handleSendTransaction(b64, opts) {
    this.sendAttempts++;
    if (typeof this.onSend === 'function') await this.onSend({ attempt: this.sendAttempts });
    if (this.failNextSend) {
      const f = this.failNextSend;
      this.failNextSend = null;
      throw new MockRpcError(f.code ?? -32002, f.message ?? 'Transaction simulation failed', f.data ?? null);
    }
    const tx = await this._executeTxB64(b64);
    this.sentTxs.push(tx);
    this.sendCalls.push({ opts: { ...(opts || {}) }, signature: tx.signature });
    return tx.signature;
  }

  async _executeTxB64(b64) {
    const wire = fromBase64(b64);
    const parsed = parseLegacyWire(wire);
    const feePayer = parsed.accountKeys[0];
    if (feePayer !== this.sponsorPubkey) throw new MockRpcError(-32002, 'unexpected fee payer');
    if (parsed.header.numRequiredSignatures !== 1 || parsed.signatures.length !== 1) {
      throw new MockRpcError(-32002, `expected exactly 1 signature, got ${parsed.signatures.length}`);
    }
    const sigOk = await verifyEd25519(b58decode(this.sponsorPubkey), parsed.messageBytes, parsed.signatures[0]);
    if (!sigOk) throw new MockRpcError(-32002, 'Transaction signature verification failed');
    const signature = b58encode(parsed.signatures[0]);
    const preBalances = parsed.accountKeys.map((pk) => this.balanceOf(pk));

    for (const ix of parsed.instructions) {
      if (ix.programId === COMPUTE_BUDGET) continue;
      if (isSystemProgram(ix.programId)) {
        if (ix.data.length < 12 || readU32LE(ix.data, 0) !== 2) {
          throw new MockRpcError(-32002, 'unsupported system instruction');
        }
        if (ix.keys.length !== 2 || !ix.keys[0].isSigner || !ix.keys[1].isWritable) {
          throw new MockRpcError(-32002, 'bad system transfer accounts');
        }
        let lamports = 0n;
        for (let b = 0; b < 8; b++) lamports |= BigInt(ix.data[4 + b]) << BigInt(8 * b);
        const amount = Number(lamports);
        const fromAcct = this.accounts.get(ix.keys[0].pubkey);
        if (!fromAcct || fromAcct.lamports < amount) {
          throw new MockRpcError(-32002, 'insufficient lamports for transfer');
        }
        let toAcct = this.accounts.get(ix.keys[1].pubkey);
        if (!toAcct) {
          toAcct = { owner: SYSTEM_PROGRAM, lamports: 0, data: new Uint8Array(0) };
          this.accounts.set(ix.keys[1].pubkey, toAcct);
        }
        fromAcct.lamports -= amount;
        toAcct.lamports += amount;
        continue;
      }
      if (ix.programId !== this.programId) throw new MockRpcError(-32002, `unsupported program ${ix.programId}`);
      if (ix.keys.length !== 3) throw new MockRpcError(-32002, `expected 3 accounts, got ${ix.keys.length}`);
      const romPk = ix.keys[0].pubkey;
      const statePk = ix.keys[1].pubkey;
      const signerPk = ix.keys[2].pubkey;
      if (signerPk !== this.sponsorPubkey || !ix.keys[2].isSigner) {
        throw new MockRpcError(-32002, 'sponsor authority signer missing');
      }
      if (ix.keys[0].isWritable || !ix.keys[1].isWritable) {
        throw new MockRpcError(-32002, 'bad account privileges');
      }
      const op = ix.data[0];
      if (op === 0x00) {
        if (ix.data.length !== 1) throw new MockRpcError(-32002, 'bad Init data length');
        if (!this.accounts.has(romPk)) throw new MockRpcError(-32002, 'rom account missing');
        let acct = this.accounts.get(statePk);
        if (!acct) {
          acct = { owner: this.programId, lamports: 158_000_000, data: new Uint8Array(this.stateSize) };
          this.accounts.set(statePk, acct);
        }
        if (acct.owner !== this.programId
          || (acct.data.length !== COMPACT_STATE_SIZE && acct.data.length !== STATE_SIZE)) {
          throw new MockRpcError(-32002, 'state account owner/size mismatch');
        }
        const compactAcct = acct.data.length === COMPACT_STATE_SIZE;
        const initRom = this.realRoms.get(romPk) || (romPk === this.tetrisRomPubkey ? this.realRom : null);
        if (initRom) {
          const gb = new GameBoy(initRom, {
            romPubkey: b58decode(romPk),
            authPubkey: b58decode(this.sponsorPubkey),
          });
          const rc = gb.init();
          if (rc !== 0) throw new MockRpcError(-32002, `gameboy init failed (${rc})`);
          acct.data = compactAcct ? packCompactState(gb.state, COMPACT_STATE_SIZE) : gb.state.slice();
        } else {
          const full = new Uint8Array(STATE_SIZE);
          full.set(new TextEncoder().encode('GBDMG001'), 0);
          full[OFF_INITIALIZED] = 1;
          full.set(b58decode(romPk), OFF_ROM_PUBKEY);
          full.set(b58decode(this.sponsorPubkey), 112); // OFF_AUTH_16
          acct.data = compactAcct ? packCompactState(full, COMPACT_STATE_SIZE) : full;
        }
      } else if (op === 0x02) {
        if (ix.data.length !== 5) throw new MockRpcError(-32002, 'bad StepFrame data length');
        const acct = this.accounts.get(statePk);
        const compactAcct = Boolean(acct) && acct.data.length === COMPACT_STATE_SIZE;
        if (!acct || acct.owner !== this.programId || (!compactAcct && acct.data.length !== STATE_SIZE)) {
          throw new MockRpcError(-32002, 'state account missing');
        }
        let full;
        try {
          full = compactAcct ? unpackStateBytes(acct.data) : acct.data;
        } catch (err) {
          throw new MockRpcError(-32002, `invalid StateAcct RLE: ${err && err.message ? err.message : err}`);
        }
        const pinned = b58encode(full.subarray(OFF_ROM_PUBKEY, OFF_ROM_PUBKEY + 32));
        if (pinned !== romPk) throw new MockRpcError(-32002, 'rom mismatch');
        const joypadMask = ix.data[1];
        const maxInsns = ix.data[2] | (ix.data[3] << 8);
        const renderPpu = ix.data[4];
        const stepRom = this.realRoms.get(romPk) || (romPk === this.tetrisRomPubkey ? this.realRom : null);
        if (stepRom) {
          const gb = new GameBoy(stepRom, {
            romPubkey: b58decode(romPk),
            authPubkey: b58decode(this.sponsorPubkey),
          });
          gb.state = full;
          gb.view = new DataView(full.buffer, full.byteOffset, full.byteLength);
          const rc = gb.stepFrame(joypadMask, maxInsns, renderPpu);
          if (rc !== 0 && rc !== 1) throw new MockRpcError(-32002, `gameboy stepFrame failed (${rc})`);
          const dv = new DataView(full.buffer, full.byteOffset, full.byteLength);
          const frame = Number(dv.getBigUint64(OFF_FRAME_COUNT, true));
          if (this.onStep) {
            this.onStep({ state: full, statePubkey: statePk, rom: romPk, joypadMask, maxInsns, renderPpu, frame });
          }
          if (compactAcct) acct.data = packCompactState(full, COMPACT_STATE_SIZE);
        } else {
          const dv = new DataView(full.buffer, full.byteOffset, full.byteLength);
          const frame = Number(dv.getBigUint64(OFF_FRAME_COUNT, true)) + 1;
          dv.setBigUint64(OFF_FRAME_COUNT, BigInt(frame), true);
          if (this.onStep) {
            this.onStep({ state: full, statePubkey: statePk, rom: romPk, joypadMask, maxInsns, renderPpu, frame });
          }
          if (compactAcct) acct.data = packCompactState(full, COMPACT_STATE_SIZE);
        }
      } else {
        throw new MockRpcError(-32002, `bad instruction opcode ${op}`);
      }
    }

    const fee = 5000;
    const postBalances = parsed.accountKeys.map((pk) => this.balanceOf(pk));
    postBalances[0] -= fee;
    this.accounts.get(feePayer).lamports -= fee;

    const record = this.recordTx({
      signature,
      parsed,
      preBalances,
      postBalances,
      fee,
      metaErr: null,
      blockTime: Math.floor(Date.now() / 1000),
      accountKeyFormat: 'strings',
    });
    return { signature, record, ...parsed };
  }

  async handleJitoFetch(url, body) {
    this.jitoCalls.push({ url, body });
    if (this.jitoHttpStatus !== 200) {
      return new Response('jito unavailable', { status: this.jitoHttpStatus });
    }
    if (this.jitoDropAcceptedBundle) {
      return new Response(JSON.stringify({ jsonrpc: '2.0', id: body.id, result: 'dropped-bundle-id' }), {
        status: 200,
        headers: { 'content-type': 'application/json' },
      });
    }
    try {
      const result = await this.handle('sendBundle', body.params || []);
      return new Response(JSON.stringify({ jsonrpc: '2.0', id: body.id, result }), {
        status: 200,
        headers: { 'content-type': 'application/json' },
      });
    } catch (err) {
      if (err instanceof MockRpcError) {
        return new Response(JSON.stringify({
          jsonrpc: '2.0',
          id: body.id,
          error: { code: err.rpcCode, message: err.message, data: err.rpcData },
        }), { status: 200, headers: { 'content-type': 'application/json' } });
      }
      throw err;
    }
  }

  async handle(method, params) {
    switch (method) {
      case 'getLatestBlockhash':
        this.blockhashCalls++;
        return { value: { blockhash: BLOCKHASH, lastValidBlockHeight: 999_999 } };
      case 'getMinimumBalanceForRentExemption':
        return 158_000_000;
      case 'getBalance':
        return { value: this.balanceOf(params[0]) };
      case 'getAccountInfo': {
        const acct = this.accounts.get(params[0]);
        return {
          value: acct ? {
            data: [toBase64(acct.data), 'base64'],
            executable: false,
            lamports: acct.lamports,
            owner: acct.owner,
            rentEpoch: 0,
            space: acct.data.length,
          } : null,
        };
      }
      case 'getSignaturesForAddress': {
        this.sigFetchCount++;
        const limit = params[1] && Number.isInteger(params[1].limit) ? params[1].limit : 1000;
        return this.signatures.slice(0, limit);
      }
      case 'getTransaction': {
        this.txFetchCount++;
        const txOpts = params[1] || {};
        this.txVersionSeen.push(txOpts.maxSupportedTransactionVersion);
        if (this.rejectTxVersion1 && txOpts.maxSupportedTransactionVersion === 1) {
          throw new MockRpcError(-32602, 'Invalid params: unsupported transaction version');
        }
        return this.txs.get(params[0]) || null;
      }
      case 'sendTransaction':
        return this.handleSendTransaction(params[0], params[1]);
      case 'sendBundle': {
        const b64Txs = params[0];
        if (!Array.isArray(b64Txs) || b64Txs.length === 0) {
          throw new MockRpcError(-32602, 'sendBundle requires a non-empty tx array');
        }
        const txs = [];
        for (const b64 of b64Txs) txs.push(await this._executeTxB64(b64));
        return { bundleId: `bundle-${txs.length}` };
      }
      case 'getSignatureStatuses':
        return {
          value: params[0].map((sig) => {
            const tx = this.txs.get(sig);
            return tx ? {
              slot: tx.slot,
              confirmations: 1,
              err: tx.meta.err,
              confirmationStatus: 'processed',
              status: { Ok: null },
            } : null;
          }),
        };
      default:
        throw new MockRpcError(-32601, `Method not found: ${method}`);
    }
  }
}

let ACTIVE_MOCK = null;
globalThis.fetch = async (url, init) => {
  if (!ACTIVE_MOCK) throw new Error('No active mock RPC');
  const body = JSON.parse(init.body);
  if (body && body.method === 'sendBundle') {
    return ACTIVE_MOCK.handleJitoFetch(String(url), body);
  }
  try {
    const result = await ACTIVE_MOCK.handle(body.method, body.params || []);
    return new Response(JSON.stringify({ jsonrpc: '2.0', id: body.id, result }), {
      status: 200,
      headers: { 'content-type': 'application/json' },
    });
  } catch (err) {
    if (err instanceof MockRpcError) {
      return new Response(JSON.stringify({
        jsonrpc: '2.0',
        id: body.id,
        error: { code: err.rpcCode, message: err.message, data: err.rpcData },
      }), { status: 200, headers: { 'content-type': 'application/json' } });
    }
    throw err;
  }
};
const mockFetch = globalThis.fetch;

// ---------------------------------------------------------------------------
// Environment + request helpers
// ---------------------------------------------------------------------------
const SPONSOR_SEED = Uint8Array.from({ length: 32 }, (_, i) => (i * 11 + 5) & 0xff);
let sponsorKp = null;
let sponsorSecret = null;
const senderKpCache = new Map();

async function initSponsor() {
  sponsorKp = await keypairFromSeed(SPONSOR_SEED);
  sponsorSecret = JSON.stringify(Array.from(concatBytes(SPONSOR_SEED, sponsorKp.pubBytes)));
}

async function getSender(label) {
  if (!senderKpCache.has(label)) {
    const seed = new Uint8Array(crypto.createHash('sha256').update(`sender:${label}`).digest());
    senderKpCache.set(label, await keypairFromSeed(seed));
  }
  return senderKpCache.get(label);
}

function sha256Hex(text) {
  return crypto.createHash('sha256').update(text).digest('hex');
}

function slotPubkeyFor(i) {
  return b58encode(new Uint8Array(crypto.createHash('sha256').update(`pool-slot:${i}`).digest()));
}

function freshEnv({ poolSize = 5, ipSalt = 'test-salt', withSecret = true, stateSize = COMPACT_STATE_SIZE, realGameBoy = false, withGameScoresMigration = true } = {}) {
  const sqlite = new DatabaseSync(':memory:');
  sqlite.exec(readFileSync(MIGRATION_PATH, 'utf8'));
  if (withGameScoresMigration) sqlite.exec(readFileSync(MIGRATION_PATH_2, 'utf8'));
  const db = new D1Database(sqlite);
  for (let i = 0; i < poolSize; i++) {
    sqlite.prepare('INSERT INTO pool_slots (slot_id, state_pubkey, lease_expires_at) VALUES (?, ?, 0)').run(i, slotPubkeyFor(i));
  }
  const mock = new MockSolanaRpc({
    sponsorPubkey: sponsorKp.pubkey,
    programId: DEFAULT_PROGRAM_ID,
    tetrisRomPubkey: TETRIS_ROM_PUBKEY,
    signerRomPubkey: DEFAULT_SIGNER_ROM_PUBKEY,
    stateSize,
  });
  mock.addRomAccount(TETRIS_ROM_PUBKEY);
  mock.addRomAccount(HOPPER_ROM_PUBKEY);
  mock.addRomAccount(DEFAULT_SIGNER_ROM_PUBKEY);
  if (realGameBoy) {
    mock.realRom = TETRIS_ROM_BYTES;
    mock.realRoms.set(TETRIS_ROM_PUBKEY, TETRIS_ROM_BYTES);
    mock.realRoms.set(HOPPER_ROM_PUBKEY, HOPPER_ROM_BYTES);
  }
  const env = {
    DB: db,
    SOLANA_RPC_URL: 'https://mock.rpc.local',
    PROGRAM_ID: DEFAULT_PROGRAM_ID,
    SIGNER_ROM_PUBKEY: DEFAULT_SIGNER_ROM_PUBKEY,
    TETRIS_ROM_PUBKEY,
    HOPPER_ROM_PUBKEY,
    IP_HASH_SALT: ipSalt,
    DISABLE_PREWARM: '1',
  };
  if (withSecret) env.SPONSOR_SECRET_KEY = sponsorSecret;
  ACTIVE_MOCK = mock;
  return { sqlite, db, mock, env };
}

function makeCtx(env, { method = 'GET', path = '/', token = null, ip = IP_A, body, rawBody, waitUntil = null } = {}) {
  const headers = {};
  if (token) headers.authorization = `Bearer ${token}`;
  if (ip) headers['cf-connecting-ip'] = ip;
  const init = { method, headers };
  if (rawBody !== undefined) {
    headers['content-type'] = 'application/json';
    init.body = rawBody;
  } else if (body !== undefined) {
    headers['content-type'] = 'application/json';
    init.body = JSON.stringify(body);
  }
  return {
    request: new Request(`https://arcade.test${path}`, init),
    env,
    params: {},
    waitUntil(promise) {
      if (typeof waitUntil === 'function') waitUntil(promise);
    },
    next() {},
  };
}

async function call(handler, ctx) {
  const res = await handler(ctx);
  let json = null;
  try {
    json = await res.json();
  } catch {
    json = null;
  }
  return { status: res.status, json, res };
}

async function withFetch(fn, run) {
  const prev = globalThis.fetch;
  globalThis.fetch = fn;
  try {
    return await run();
  } finally {
    globalThis.fetch = prev;
  }
}

function jsonRpcResponse(body, payload, status = 200) {
  return new Response(JSON.stringify({ jsonrpc: '2.0', id: body.id, ...payload }), {
    status,
    headers: { 'content-type': 'application/json' },
  });
}

function writeTetrisState(state, { score, lines, level, hramC0, ffe1 }) {
  if (score) {
    state[TETRIS_OFFSETS.SCORE] = score[0];
    state[TETRIS_OFFSETS.SCORE + 1] = score[1];
    state[TETRIS_OFFSETS.SCORE + 2] = score[2];
  }
  if (lines) {
    state[TETRIS_OFFSETS.LINES] = lines[0];
    state[TETRIS_OFFSETS.LINES + 1] = lines[1];
  }
  if (level !== undefined) state[TETRIS_OFFSETS.LEVEL] = level;
  if (hramC0 !== undefined) state[TETRIS_OFFSETS.HRAM_C0] = hramC0;
  if (ffe1 !== undefined) state[TETRIS_OFFSETS.FFE1] = ffe1;
}

function writeHopperState(state, { magic = [0x42, 0x48], phase, score, chips, speed } = {}) {
  state[HOPPER_OFFSETS.MAGIC0] = magic[0];
  state[HOPPER_OFFSETS.MAGIC1] = magic[1];
  if (phase !== undefined) state[HOPPER_OFFSETS.PHASE] = phase;
  const dv = new DataView(state.buffer, state.byteOffset, state.byteLength);
  if (score !== undefined) dv.setUint32(HOPPER_OFFSETS.SCORE, score, true);
  if (chips !== undefined) dv.setUint16(HOPPER_OFFSETS.CHIPS, chips, true);
  if (speed !== undefined) state[HOPPER_OFFSETS.SPEED] = speed;
}

function dbPlayer(sqlite, token) {
  return sqlite.prepare('SELECT * FROM players WHERE token_hash = ?').get(sha256Hex(token));
}

function dbSlot(sqlite, slotId) {
  return sqlite.prepare('SELECT * FROM pool_slots WHERE slot_id = ?').get(slotId);
}

function shortWallet(w) {
  return `${w.slice(0, 4)}…${w.slice(-4)}`;
}

// ===========================================================================
// Main scenario (tests 1-5 of the spec) in one shared environment
// ===========================================================================
await initSponsor();
let senderA = null;
let senderB = null;
let senderX = null;
senderA = await getSender('A');
senderB = await getSender('B');
senderX = await getSender('X');

const MAIN = freshEnv();
const { sqlite: mainSqlite, mock: mainMock, env: mainEnv } = MAIN;

// Step script for the main env: one entry per executed StepFrame instruction.
let mainStepScript = [];
let mainStepIdx = 0;
function setMainScript(entries) {
  mainStepScript = entries;
  mainStepIdx = 0;
  mainMock.onStep = ({ state }) => {
    const fn = mainStepScript[Math.min(mainStepIdx, mainStepScript.length - 1)];
    mainStepIdx++;
    if (fn) fn(state);
  };
}

const SLOT0 = slotPubkeyFor(0);
let bootSlot = null;
let bootSig = null;
let sigStepDecoy = null;
let sigStepGameplay = null;
let sigStepGameOver = null;

await section('1. status + auth', async () => {
  const noAuth = await call(statusGet, makeCtx(mainEnv, { path: '/api/status' }));
  eq(noAuth.status, 401, 'status without token -> 401');
  eq(noAuth.json?.ok, false, 'status without token ok=false');

  const shortTok = await call(statusGet, makeCtx(mainEnv, { path: '/api/status', token: 'abc123' }));
  eq(shortTok.status, 401, 'status with short token -> 401');

  const badCharTok = await call(statusGet, makeCtx(mainEnv, { path: '/api/status', token: `${'a'.repeat(63)}!` }));
  eq(badCharTok.status, 401, 'status with non-alphanumeric token -> 401');

  const r = await call(statusGet, makeCtx(mainEnv, { path: '/api/status', token: TOKEN_A }));
  eq(r.status, 200, 'new visitor status -> 200');
  eq(r.json?.ok, true, 'status ok=true');
  eq(r.json?.arcadeEnabled, true, 'arcadeEnabled=true');
  eq(r.json?.sponsorPubkey, sponsorKp.pubkey, 'sponsorPubkey derived from SPONSOR_SECRET_KEY');
  eq(r.json?.lamportsPerCredit, 5000, 'lamportsPerCredit=5000');
  eq(r.json?.freeMaxTxs, 360, 'freeMaxTxs=360');
  eq(r.json?.poolTotal, 5, 'poolTotal=5');
  eq(r.json?.poolAvailable, 5, 'poolAvailable=5');
  eq(r.json?.player?.freeState, 0, 'new visitor freeState=0');
  eq(r.json?.player?.freeTxsLeft, 360, 'new visitor freeTxsLeft=360');
  eq(r.json?.player?.txCredits, 0, 'new visitor txCredits=0');
  eq(r.json?.player?.canPlay, true, 'new visitor canPlay=true');
  eq(r.json?.player?.senderWallet, null, 'new visitor senderWallet=null');
  eq(r.json?.player?.displayName, null, 'new visitor displayName=null');
  eq(r.json?.player?.activeSlotPubkey, null, 'new visitor activeSlotPubkey=null');

  // Raw bearer token is never stored; only its SHA-256 hex is.
  const row = dbPlayer(mainSqlite, TOKEN_A);
  eq(row?.token_hash, sha256Hex(TOKEN_A), 'players.token_hash = sha256(token)');
  check(!JSON.stringify(row).includes(TOKEN_A), 'raw token absent from players row');

  const lb = await call(leaderboardGet, makeCtx(mainEnv, { path: '/api/leaderboard', token: null }));
  eq(lb.status, 200, 'leaderboard without token -> 200');
  eq(lb.json?.ok, true, 'leaderboard ok=true');
  eq(lb.json?.sponsorPubkey, sponsorKp.pubkey, 'leaderboard sponsorPubkey');
  deepEq(lb.json?.entries, [], 'leaderboard empty initially');
});

await section('2. free boot claims slot 0 (name required, Tetris-only)', async () => {
  // 7 boot StepFrames: Tx #1 runs frames 1-2, Tx #2 fast-forwards frames 3-7.
  // Frames 1-6 leave the LCD off; frame 7 turns the LCD on (ffe1 = 0x25, visible Tetris screen).
  setMainScript([
    () => {},
    () => {},
    () => {},
    () => {},
    () => {},
    () => {},
    (s) => writeTetrisState(s, { score: [0x99, 0x99, 0x99], lines: [0x9a, 0x00], level: 0x09, hramC0: 0x77, ffe1: 0x25 }),
  ]);

  const badJson = await call(bootPost, makeCtx(mainEnv, { method: 'POST', path: '/api/boot', token: TOKEN_A, rawBody: '{not json' }));
  eq(badJson.status, 400, 'boot malformed JSON -> 400');

  const beforeFailTxs = mainMock.sentTxs.length;

  const badCart = await call(bootPost, makeCtx(mainEnv, { method: 'POST', path: '/api/boot', token: TOKEN_A, body: { cartId: 'not_a_cart', displayName: 'alice' } }));
  eq(badCart.status, 400, 'boot invalid cartId -> 400');
  eq(badCart.json?.error, TETRIS_ONLY_ERROR, 'boot invalid cartId exact Tetris-only message');

  for (const legacyCart of ['v2_pq', 'legacy_multi_danger', 'v0_alt', 'v1']) {
    const lc = await call(bootPost, makeCtx(mainEnv, { method: 'POST', path: '/api/boot', token: TOKEN_A, body: { cartId: legacyCart, displayName: 'alice' } }));
    eq(lc.status, 400, `boot ${legacyCart} rejected -> 400`);
    eq(lc.json?.error, TETRIS_ONLY_ERROR, `boot ${legacyCart} exact Tetris-only message`);
  }

  const noName = await call(bootPost, makeCtx(mainEnv, { method: 'POST', path: '/api/boot', token: TOKEN_A, ip: IP_A, body: { cartId: 'tetris' } }));
  eq(noName.status, 400, 'boot without leaderboard name -> 400');
  eq(noName.json?.ok, false, 'NAME_REQUIRED ok=false');
  eq(noName.json?.code, 'NAME_REQUIRED', 'NAME_REQUIRED code');
  eq(noName.json?.error, NAME_REQUIRED_ERROR, 'NAME_REQUIRED exact message');

  const blankName = await call(bootPost, makeCtx(mainEnv, { method: 'POST', path: '/api/boot', token: TOKEN_A, ip: IP_A, body: { cartId: 'tetris', displayName: '  \u0000\u0007  ' } }));
  eq(blankName.status, 400, 'boot with control-only displayName -> 400');
  eq(blankName.json?.code, 'NAME_REQUIRED', 'control-only displayName -> NAME_REQUIRED');

  const numName = await call(bootPost, makeCtx(mainEnv, { method: 'POST', path: '/api/boot', token: TOKEN_A, ip: IP_A, body: { cartId: 'tetris', displayName: 42 } }));
  eq(numName.status, 400, 'boot with non-string displayName -> 400');
  eq(numName.json?.code, 'NAME_REQUIRED', 'non-string displayName -> NAME_REQUIRED');

  eq(dbPlayer(mainSqlite, TOKEN_A)?.free_state, 0, 'failed boot attempts leave free_state=0');
  eq(dbPlayer(mainSqlite, TOKEN_A)?.free_txs_used, 0, 'failed boot attempts consume no free txs');
  eq(dbSlot(mainSqlite, 0).leased_by, null, 'failed boot attempts do not lease slot0');
  eq(mainMock.sentTxs.length, beforeFailTxs, 'failed boot attempts send no tx');

  // cartId omitted -> defaults to tetris; displayName is sanitized and persisted.
  const r = await call(bootPost, makeCtx(mainEnv, { method: 'POST', path: '/api/boot', token: TOKEN_A, ip: IP_A, body: { displayName: '  alice  ' } }));
  eq(r.status, 200, 'boot with default cartId -> 200');
  eq(r.json?.ok, true, 'boot ok=true');
  eq(r.json?.poolAvailable, 4, 'boot returns live poolAvailable=4');
  eq(r.json?.player?.displayName, 'alice', 'boot sanitizes+pins displayName=alice');
  eq(dbPlayer(mainSqlite, TOKEN_A)?.display_name, 'alice', 'db display_name=alice after boot');
  bootSig = r.json?.signature;
  bootSlot = r.json?.slotPubkey;
  eq(bootSlot, SLOT0, 'boot claims pool slot 0');
  check(typeof bootSig === 'string' && b58decode(bootSig).length === 64, 'boot signature is a 64-byte base58 signature');
  eq(r.json?.bootSignatures?.length, 2, 'boot returns 2 bootSignatures (init + fast-forward)');
  eq(r.json?.signature, r.json?.bootSignatures?.[1], 'boot signature = final fast-forward tx signature');
  check(b58decode(r.json?.bootSignatures?.[0] || '').length === 64, 'bootSignatures[0] is a 64-byte base58 signature');

  const stateBytes = fromBase64(r.json?.stateBase64 || '');
  eq(stateBytes.length, COMPACT_STATE_SIZE, 'boot stateBase64 decodes to 8,192 B compact Zero-RLE StateAcct');
  eq(mainMock.accounts.get(SLOT0)?.data.length, COMPACT_STATE_SIZE, 'on-chain slot0 account is 8,192 B compact');
  const parsed = parseStateAccount(stateBytes);
  eq(parsed.compact, true, 'boot StateAcct compact=true');
  eq(parsed.raw.length, STATE_SIZE, 'parseStateAccount unpacks compact state to 22,560 B');
  eq(parsed.initialized, 1, 'boot StateAcct initialized=1');
  eq(parsed.frameCount, 7, 'boot StateAcct frameCount=7 (fast-forwarded to visible screen)');
  eq(parseTetrisMetrics(parsed.raw).ffe1, 0x25, 'boot StateAcct lands on visible Tetris screen (ffe1=0x25)');
  eq(parsed.romPubkey, TETRIS_ROM_PUBKEY, 'boot StateAcct pins TETRIS_ROM_PUBKEY at offset 80');

  eq(r.json?.player?.freeState, 1, 'boot player.freeState=1');
  eq(r.json?.player?.freeTxsLeft, 359, 'boot player.freeTxsLeft=359');
  eq(r.json?.player?.activeSlotPubkey, SLOT0, 'boot player.activeSlotPubkey=slot0');
  eq(r.json?.player?.canPlay, true, 'boot player.canPlay=true');
  eq(r.json?.player?.txCredits, 0, 'boot did not consume credits');

  const row = dbPlayer(mainSqlite, TOKEN_A);
  eq(row.free_state, 1, 'db free_state=1');
  eq(row.free_txs_used, 1, 'db free_txs_used=1');
  const slot = dbSlot(mainSqlite, 0);
  eq(slot.leased_by, sha256Hex(TOKEN_A), 'slot0 leased_by=sha256(A)');
  eq(slot.cart_id, 'tetris', 'slot0 cart_id=tetris (default when cartId omitted)');
  eq(slot.in_game_seen, 0, 'slot0 in_game_seen=0');
  const nowAfterBoot = Math.floor(Date.now() / 1000);
  check(
    slot.lease_expires_at >= nowAfterBoot + DEAD_TAB_TTL_SEC - 5
      && slot.lease_expires_at <= nowAfterBoot + DEAD_TAB_TTL_SEC + 5,
    'slot0 lease_expires_at set to 3-minute dead-tab heartbeat',
  );

  // IPs are hashed with the salt, never stored raw.
  const claim = mainSqlite.prepare('SELECT * FROM ip_free_claims').get();
  eq(claim?.ip_hash, sha256Hex(IP_A + 'test-salt'), 'ip_hash = sha256(ip + salt)');
  check(!JSON.stringify(claim).includes(IP_A), 'raw IP absent from ip_free_claims');

  // Verify the exact 3-account ABI of both boot txs (Tx #1: init + 2 frames; Tx #2: 5 fast-forward frames).
  eq(mainMock.sentTxs.length, 2, 'two boot txs sent (init + fast-forward)');
  const tx1 = mainMock.sentTxs[0];
  const tx2 = mainMock.sentTxs[1];
  eq(r.json?.bootSignatures?.[0], tx1.signature, 'bootSignatures[0] = Tx #1 signature');
  eq(r.json?.bootSignatures?.[1], tx2.signature, 'bootSignatures[1] = Tx #2 signature');
  eq(r.json?.signature, tx2.signature, 'response signature = Tx #2 signature');

  eq(tx1.header.numRequiredSignatures, 1, 'boot Tx #1 requires 1 signature (sponsor deduped)');
  eq(tx1.signatures.length, 1, 'boot Tx #1 carries 1 signature');
  eq(tx1.accountKeys[0], sponsorKp.pubkey, 'Tx #1 sponsor is fee payer at account index 0');
  eq(tx1.accountKeys.filter((k) => k === sponsorKp.pubkey).length, 1, 'Tx #1 sponsor appears exactly once in account keys');
  eq(tx1.instructions.length, 4, 'boot Tx #1 has 4 instructions (CU + Init + 2 StepFrame)');
  eq(tx1.instructions[0].programId, COMPUTE_BUDGET, 'boot Tx #1 ix0 = ComputeBudget');
  eq(tx1.instructions[0].data[0], 2, 'boot Tx #1 ix0 SetComputeUnitLimit discriminator');
  eq(readU32LE(tx1.instructions[0].data, 1), 1_400_000, 'boot Tx #1 cuLimit = 1,400,000');
  eq(tx1.instructions[1].programId, DEFAULT_PROGRAM_ID, 'boot Tx #1 ix1 = gameboy program');
  deepEq([...tx1.instructions[1].data], [0], 'boot Tx #1 ix1 data = [0x00]');
  deepEq(tx1.instructions[1].keys.map((k) => k.pubkey), [TETRIS_ROM_PUBKEY, SLOT0, sponsorKp.pubkey], 'initIx 3 accounts [rom, state, sponsor]');
  deepEq(tx1.instructions[1].keys.map((k) => [k.isSigner, k.isWritable]), [[false, false], [false, true], [true, true]], 'initIx account flags (sponsor signer+writable as fee payer)');
  eq(tx1.instructions[2].programId, DEFAULT_PROGRAM_ID, 'boot Tx #1 ix2 = gameboy program');
  deepEq([...tx1.instructions[2].data], [2, 0, 25000 & 0xff, (25000 >> 8) & 0xff, 0], 'boot Tx #1 ix2 StepFrame data [2, bootJoy=0, 25000, renderPpu=0]');
  deepEq([...tx1.instructions[3].data], [2, 0, 25000 & 0xff, (25000 >> 8) & 0xff, 1], 'boot Tx #1 ix3 StepFrame data [2, bootJoy=0, 25000, renderPpu=1]');
  deepEq(tx1.instructions[2].keys.map((k) => k.pubkey), [TETRIS_ROM_PUBKEY, SLOT0, sponsorKp.pubkey], 'Tx #1 StepFrame 3 accounts [rom, state, sponsor]');

  eq(tx2.header.numRequiredSignatures, 1, 'boot Tx #2 requires 1 signature (sponsor deduped)');
  eq(tx2.signatures.length, 1, 'boot Tx #2 carries 1 signature');
  eq(tx2.accountKeys[0], sponsorKp.pubkey, 'Tx #2 sponsor is fee payer at account index 0');
  eq(tx2.accountKeys.filter((k) => k === sponsorKp.pubkey).length, 1, 'Tx #2 sponsor appears exactly once in account keys');
  eq(tx2.instructions.length, 6, 'boot Tx #2 has 6 instructions (CU + 5 StepFrame)');
  eq(tx2.instructions[0].programId, COMPUTE_BUDGET, 'boot Tx #2 ix0 = ComputeBudget');
  eq(readU32LE(tx2.instructions[0].data, 1), 1_400_000, 'boot Tx #2 cuLimit = 1,400,000');
  deepEq([...tx2.instructions[1].data], [2, 0, 25000 & 0xff, (25000 >> 8) & 0xff, 0], 'boot Tx #2 ix1 StepFrame data [2, joy=0, 25000, renderPpu=0]');
  deepEq([...tx2.instructions[2].data], [2, 0, 25000 & 0xff, (25000 >> 8) & 0xff, 0], 'boot Tx #2 ix2 StepFrame data [2, joy=0, 25000, renderPpu=0]');
  deepEq([...tx2.instructions[3].data], [2, 0, 17000 & 0xff, (17000 >> 8) & 0xff, 0], 'boot Tx #2 ix3 StepFrame data [2, joy=0, 17000, renderPpu=0]');
  deepEq([...tx2.instructions[4].data], [2, 0, 17000 & 0xff, (17000 >> 8) & 0xff, 0], 'boot Tx #2 ix4 StepFrame data [2, joy=0, 17000, renderPpu=0]');
  deepEq([...tx2.instructions[5].data], [2, 0, 17000 & 0xff, (17000 >> 8) & 0xff, 1], 'boot Tx #2 ix5 StepFrame data [2, joy=0, 17000, renderPpu=1]');
  for (let i = 1; i <= 5; i++) {
    eq(tx2.instructions[i].programId, DEFAULT_PROGRAM_ID, `boot Tx #2 ix${i} = gameboy program`);
    deepEq(tx2.instructions[i].keys.map((k) => k.pubkey), [TETRIS_ROM_PUBKEY, SLOT0, sponsorKp.pubkey], `boot Tx #2 ix${i} 3 accounts [rom, state, sponsor]`);
  }

  const st = await call(statusGet, makeCtx(mainEnv, { path: '/api/status', token: TOKEN_A, ip: IP_A }));
  eq(st.json?.poolAvailable, 4, 'status poolAvailable=4 after boot');
  eq(st.json?.player?.activeSlotPubkey, SLOT0, 'status activeSlotPubkey=slot0');
});

await section('3. same-IP incognito free claim blocked', async () => {
  const beforeTxs = mainMock.sentTxs.length;
  const r1 = await call(bootPost, makeCtx(mainEnv, { method: 'POST', path: '/api/boot', token: TOKEN_B, ip: IP_A, body: { cartId: 'tetris', displayName: 'incognito' } }));
  eq(r1.status, 402, 'same-IP incognito boot -> 402');
  eq(r1.json?.ok, false, '402 ok=false');
  eq(r1.json?.code, 'NEED_TOPUP', '402 code=NEED_TOPUP');
  eq(r1.json?.error, FREE_CLAIMED_IP_ERROR, '402 exact same-IP message');
  eq(dbPlayer(mainSqlite, TOKEN_B)?.free_state, 2, 'incognito player free_state set to 2');
  eq(dbPlayer(mainSqlite, TOKEN_B)?.free_txs_used, 0, 'incognito player free_txs_used=0');
  eq(mainMock.sentTxs.length, beforeTxs, 'no tx sent for blocked incognito');
  eq(dbSlot(mainSqlite, 0).leased_by, sha256Hex(TOKEN_A), 'slot0 still leased by A');

  const r2 = await call(bootPost, makeCtx(mainEnv, { method: 'POST', path: '/api/boot', token: TOKEN_B, ip: IP_A, body: { cartId: 'tetris', displayName: 'incognito' } }));
  eq(r2.status, 402, 'incognito second boot -> 402');
  eq(r2.json?.code, 'NEED_TOPUP', 'second boot code=NEED_TOPUP');
  eq(r2.json?.error, FREE_ATTEMPT_OVER_ERROR, 'second boot exact free-attempt-over message');

  const st = await call(statusGet, makeCtx(mainEnv, { path: '/api/status', token: TOKEN_B, ip: IP_A }));
  eq(st.json?.player?.freeState, 2, 'incognito status freeState=2');
  eq(st.json?.player?.freeTxsLeft, 0, 'incognito status freeTxsLeft=0');
  eq(st.json?.player?.canPlay, false, 'incognito status canPlay=false');
});

await section('4. tetris steps, BCD score, leaderboard, free-run game over', async () => {
  // Step 4a: non-gameplay state (ffe1=0x01) carrying a decoy BCD score -> must NOT record.
  setMainScript([
    (s) => writeTetrisState(s, { score: [0x56, 0x34, 0x12], lines: [0x9a, 0x00], level: 0x09, hramC0: 0x00, ffe1: 0x01 }),
  ]);
  const r1 = await call(stepPost, makeCtx(mainEnv, {
    method: 'POST', path: '/api/step', token: TOKEN_A, ip: IP_A,
    body: { slotPubkey: SLOT0, frames: [{ joypadMask: 0, maxInsns: 25000, renderPpu: 1 }] },
  }));
  eq(r1.status, 200, 'step decoy -> 200');
  eq(r1.json?.ok, true, 'step decoy ok=true');
  sigStepDecoy = r1.json?.signature;
  deepEq(r1.json?.tetris, { score: 123456, lines: 0, level: 9, gameOver: false, freeRunJustEnded: false, runBestScore: 0 }, 'decoy tetris metrics (invalid BCD lines -> 0)');
  eq(r1.json?.poolAvailable, 4, 'step response carries live poolAvailable=4');
  eq(r1.json?.player?.bestScore, 0, 'decoy score not recorded before in_game_seen');
  eq(r1.json?.player?.bestTxSig, null, 'decoy bestTxSig stays null');
  eq(r1.json?.player?.freeState, 1, 'decoy freeState stays 1');
  eq(r1.json?.player?.freeTxsLeft, 358, 'step 4a freeTxsLeft=358');

  const tx1 = mainMock.sentTxs[mainMock.sentTxs.length - 1];
  eq(tx1.instructions.length, 2, 'single-frame step tx has 2 instructions (CU + StepFrame)');
  eq(readU32LE(tx1.instructions[0].data, 1), 1_400_000, 'default step cuLimit=1,400,000');
  deepEq([...tx1.instructions[1].data], [2, 0, 25000 & 0xff, (25000 >> 8) & 0xff, 1], 'step frame data [2, joy=0, 25000, render=1]');
  deepEq(tx1.instructions[1].keys.map((k) => k.pubkey), [TETRIS_ROM_PUBKEY, SLOT0, sponsorKp.pubkey], 'step 3 accounts [rom, state, sponsor]');
  eq(tx1.header.numRequiredSignatures, 1, 'step tx has 1 signer');

  const lb0 = await call(leaderboardGet, makeCtx(mainEnv, { path: '/api/leaderboard' }));
  deepEq(lb0.json?.entries, [], 'leaderboard still empty after decoy score');

  // Step 4b: active gameplay (ffe1=0x00, Type-A hramC0=0x37), score [0x50,0x24,0x01] -> 12,450, lines 18, level 2.
  setMainScript([
    (s) => writeTetrisState(s, { score: [0x50, 0x24, 0x01], lines: [0x18, 0x00], level: 0x02, hramC0: 0x37, ffe1: 0x00 }),
  ]);
  const r2 = await call(stepPost, makeCtx(mainEnv, {
    method: 'POST', path: '/api/step', token: TOKEN_A, ip: IP_A,
    body: { slotPubkey: SLOT0, frames: [{ joypadMask: 0x80, maxInsns: 25000, renderPpu: 1 }] },
  }));
  eq(r2.status, 200, 'step gameplay -> 200');
  sigStepGameplay = r2.json?.signature;
  deepEq(r2.json?.tetris, { score: 12450, lines: 18, level: 2, gameOver: false, freeRunJustEnded: false, runBestScore: 12450 }, 'gameplay tetris metrics 12450/18/2');
  eq(r2.json?.poolAvailable, 4, 'gameplay step poolAvailable still 4 (slot0 leased)');
  eq(r2.json?.player?.bestScore, 12450, 'player bestScore=12450');
  eq(r2.json?.player?.bestLines, 18, 'player bestLines=18');
  eq(r2.json?.player?.bestLevel, 2, 'player bestLevel=2');
  eq(r2.json?.player?.bestTxSig, sigStepGameplay, 'player bestTxSig=gameplay step sig');
  eq(r2.json?.player?.freeState, 1, 'freeState still 1 during gameplay');
  eq(dbSlot(mainSqlite, 0).in_game_seen, 1, 'slot in_game_seen=1 after ffe1=0x00');
  eq(dbSlot(mainSqlite, 0).run_best_score, 12450, 'slot run_best_score=12450');

  const lb1 = await call(leaderboardGet, makeCtx(mainEnv, { path: '/api/leaderboard' }));
  eq(lb1.json?.entries?.length, 1, 'leaderboard has 1 entry');
  const e1 = lb1.json?.entries?.[0] || {};
  eq(e1.rank, 1, 'leaderboard rank 1');
  eq(e1.score, 12450, 'leaderboard score 12450');
  eq(e1.lines, 18, 'leaderboard lines 18');
  eq(e1.level, 2, 'leaderboard level 2');
  eq(e1.txSig, sigStepGameplay, 'leaderboard txSig = verified on-chain step signature');
  eq(e1.statePubkey, SLOT0, 'leaderboard statePubkey=slot0');
  eq(e1.displayName, 'alice', 'leaderboard displayName = boot displayName');
  eq(e1.senderWallet, null, 'leaderboard senderWallet null before registration');

  // Step 4c: Game Over (ffe1=0x04) -> free run ends, best score/sig unchanged.
  setMainScript([
    (s) => writeTetrisState(s, { score: [0x50, 0x24, 0x01], lines: [0x18, 0x00], level: 0x02, hramC0: 0x37, ffe1: 0x04 }),
  ]);
  const r3 = await call(stepPost, makeCtx(mainEnv, {
    method: 'POST', path: '/api/step', token: TOKEN_A, ip: IP_A,
    body: { slotPubkey: SLOT0, frames: [{ joypadMask: 0, maxInsns: 25000, renderPpu: 1 }] },
  }));
  eq(r3.status, 200, 'step game over -> 200');
  sigStepGameOver = r3.json?.signature;
  deepEq(r3.json?.tetris, { score: 12450, lines: 18, level: 2, gameOver: true, freeRunJustEnded: true, runBestScore: 12450 }, 'game over tetris metrics + freeRunJustEnded + runBestScore');
  eq(r3.json?.player?.freeState, 2, 'player freeState=2 after game over');
  eq(r3.json?.player?.freeTxsLeft, 0, 'player freeTxsLeft=0 after game over');
  eq(r3.json?.player?.bestTxSig, sigStepGameplay, 'game over does not overwrite bestTxSig');
  eq(r3.json?.player?.canPlay, false, 'canPlay=false after free run ends');
  eq(r3.json?.player?.activeSlotPubkey, null, 'game over releases cabinet from player view');
  eq(r3.json?.poolAvailable, 5, 'free game over returns slot to pool immediately (poolAvailable=5)');
  eq(dbPlayer(mainSqlite, TOKEN_A).free_txs_used, 4, 'free_txs_used = boot + 3 steps = 4');
  const releasedSlot = dbSlot(mainSqlite, 0);
  eq(releasedSlot.leased_by, null, 'free game over releases slot0 (leased_by=null)');
  eq(releasedSlot.cart_id, null, 'free game over clears slot0 cart_id');
  eq(releasedSlot.lease_expires_at, 0, 'free game over sets lease_expires_at=0');
  eq(releasedSlot.in_game_seen, 0, 'free game over resets in_game_seen');
  eq(releasedSlot.run_best_score, 0, 'free game over resets run_best_score');
  eq(releasedSlot.run_best_lines, 0, 'free game over resets run_best_lines');
  eq(releasedSlot.run_best_level, 0, 'free game over resets run_best_level');
  eq(releasedSlot.last_tx_sig, sigStepGameOver, 'released slot keeps final game-over tx sig');

  const lb2 = await call(leaderboardGet, makeCtx(mainEnv, { path: '/api/leaderboard' }));
  eq(lb2.json?.entries?.[0]?.score, 12450, 'leaderboard score remains 12450');
  eq(lb2.json?.entries?.[0]?.txSig, sigStepGameplay, 'leaderboard txSig remains gameplay sig');

  const beforeTxs = mainMock.sentTxs.length;
  const bootAgain = await call(bootPost, makeCtx(mainEnv, {
    method: 'POST', path: '/api/boot', token: TOKEN_A, ip: IP_A, body: { cartId: 'tetris' },
  }));
  eq(bootAgain.status, 402, 'boot after free run complete -> 402');
  eq(bootAgain.json?.code, 'NEED_TOPUP', 'boot after free run code=NEED_TOPUP');
  eq(bootAgain.json?.error, FREE_ATTEMPT_OVER_ERROR, 'boot after free run exact message');
  eq(mainMock.sentTxs.length, beforeTxs, 'blocked boot sends no tx');
});

await section('5. register-wallet, top-up credits, recovery, paid play', async () => {
  const walletA = senderA.pubkey;
  const sender31 = b58encode(new Uint8Array(31).fill(9));

  const badWallet = await call(registerWalletPost, makeCtx(mainEnv, { method: 'POST', path: '/api/register-wallet', token: TOKEN_A, body: { senderWallet: 'not-a-wallet' } }));
  eq(badWallet.status, 400, 'register invalid wallet -> 400');
  const shortWalletRes = await call(registerWalletPost, makeCtx(mainEnv, { method: 'POST', path: '/api/register-wallet', token: TOKEN_A, body: { senderWallet: sender31 } }));
  eq(shortWalletRes.status, 400, 'register 31-byte pubkey -> 400');
  const sponsorRes = await call(registerWalletPost, makeCtx(mainEnv, { method: 'POST', path: '/api/register-wallet', token: TOKEN_A, body: { senderWallet: sponsorKp.pubkey } }));
  eq(sponsorRes.status, 400, 'register sponsor wallet -> 400');
  const ctrlName = await call(registerWalletPost, makeCtx(mainEnv, { method: 'POST', path: '/api/register-wallet', token: TOKEN_A, body: { senderWallet: walletA, displayName: '\u0000\u0007\u001b' } }));
  eq(ctrlName.status, 400, 'register control-only displayName -> 400');
  const numName = await call(registerWalletPost, makeCtx(mainEnv, { method: 'POST', path: '/api/register-wallet', token: TOKEN_A, body: { senderWallet: walletA, displayName: 42 } }));
  eq(numName.status, 400, 'register non-string displayName -> 400');

  const reg = await call(registerWalletPost, makeCtx(mainEnv, {
    method: 'POST', path: '/api/register-wallet', token: TOKEN_A, ip: IP_A,
    body: { senderWallet: walletA, displayName: '  her\u0000mit\u0007  ' },
  }));
  eq(reg.status, 200, 'register wallet -> 200');
  eq(reg.json?.player?.senderWallet, walletA, 'registered senderWallet');
  eq(reg.json?.player?.displayName, 'hermit', 'displayName sanitized to hermit');

  const longName = await call(registerWalletPost, makeCtx(mainEnv, {
    method: 'POST', path: '/api/register-wallet', token: TOKEN_A,
    body: { senderWallet: walletA, displayName: '  A very long display name over sixteen  ' },
  }));
  eq(longName.json?.player?.displayName, 'A very long disp', 'displayName capped at 16 chars');
  const resetName = await call(registerWalletPost, makeCtx(mainEnv, {
    method: 'POST', path: '/api/register-wallet', token: TOKEN_A,
    body: { senderWallet: walletA, displayName: 'hermit' },
  }));
  eq(resetName.json?.player?.displayName, 'hermit', 'displayName updated back to hermit');

  const emptyTopup = await call(checkTopupPost, makeCtx(mainEnv, { method: 'POST', path: '/api/check-topup', token: TOKEN_A, body: {} }));
  eq(emptyTopup.status, 200, 'check-topup with no deposits -> 200');
  eq(emptyTopup.json?.newlyCreditedTxs, 0, 'no deposits -> 0 credits');
  eq(emptyTopup.json?.newlyCreditedLamports, 0, 'no deposits -> 0 lamports');
  deepEq(emptyTopup.json?.matchedSigs, [], 'no deposits -> empty matchedSigs');

  // Adversarial txs that must NOT be credited.
  const now = Math.floor(Date.now() / 1000);
  const stale = await mainMock.addDeposit(senderA, 9_999_999, { blockTime: now - 200, label: 'stale' });
  const failedSig = await mainMock.addDeposit(senderA, 7_777_777, {
    sigErr: { InstructionError: [0, { Custom: 1 }] }, label: 'failed-sig',
  });
  const failedMeta = await mainMock.addDeposit(senderA, 6_666_666, {
    metaErr: { InstructionError: [0, 'ProgramFailedToComplete'] }, label: 'failed-meta',
  });
  const sponsorLoss = mainMock.recordTx({
    signature: mainMock.fakeSig('sponsor-loss'),
    parsed: null,
    accountKeysOverride: [sponsorKp.pubkey, SLOT0],
    preBalances: [mainMock.balanceOf(sponsorKp.pubkey), 158_000_000],
    postBalances: [mainMock.balanceOf(sponsorKp.pubkey) - 5000, 158_000_000],
    fee: 5000,
    blockTime: now,
  });
  const otherWalletDeposit = await mainMock.addDeposit(senderX, 4_444_444, { blockTime: now, label: 'other-wallet' });

  const afterAdversarial = await call(checkTopupPost, makeCtx(mainEnv, { method: 'POST', path: '/api/check-topup', token: TOKEN_A, body: {} }));
  eq(afterAdversarial.status, 200, 'check-topup adversarial -> 200');
  eq(afterAdversarial.json?.newlyCreditedTxs, 0, 'adversarial txs credit 0');
  eq(afterAdversarial.json?.newlyCreditedLamports, 0, 'adversarial txs credit 0 lamports');
  eq(afterAdversarial.json?.player?.txCredits, 0, 'player still has 0 credits');
  check(!afterAdversarial.json.matchedSigs.includes(stale.signature), 'stale deposit not matched');
  check(!afterAdversarial.json.matchedSigs.includes(failedSig.signature), 'failed sig not matched');
  check(!afterAdversarial.json.matchedSigs.includes(failedMeta.signature), 'failed meta not matched');
  check(!afterAdversarial.json.matchedSigs.includes(sponsorLoss.signature || ''), 'sponsor-loss tx not matched');
  check(!afterAdversarial.json.matchedSigs.includes(otherWalletDeposit.signature), 'other-wallet deposit not matched');

  // Real top-up: 19,342,000 lamports sponsor gain -> 3,868 credits + 2,000 remainder.
  const dep1 = await mainMock.addDeposit(senderA, 19_342_000, { blockTime: now, variant: 'strings', label: 'deposit-1' });
  const top1 = await call(checkTopupPost, makeCtx(mainEnv, { method: 'POST', path: '/api/check-topup', token: TOKEN_A, body: {} }));
  eq(top1.status, 200, 'check-topup deposit -> 200');
  eq(top1.json?.ok, true, 'check-topup ok=true');
  eq(top1.json?.newlyCreditedLamports, 19_342_000, 'newlyCreditedLamports=19,342,000');
  eq(top1.json?.newlyCreditedTxs, 3868, 'newlyCreditedTxs=3,868');
  deepEq(top1.json?.matchedSigs, [dep1.signature], 'matchedSigs=[deposit-1]');
  eq(top1.json?.player?.txCredits, 3868, 'player.txCredits=3,868');
  eq(top1.json?.player?.lamportsDeposited, 19_342_000, 'player.lamportsDeposited=19,342,000');
  eq(top1.json?.player?.canPlay, true, 'player.canPlay=true after top-up');

  const ledger = mainSqlite.prepare('SELECT * FROM credited_deposits WHERE tx_sig = ?').get(dep1.signature);
  eq(ledger?.lamports, 19_342_000, 'credited_deposits.lamports=19,342,000');
  eq(ledger?.credits_added, 3868, 'credited_deposits.credits_added=3,868');
  eq(ledger?.token_hash, sha256Hex(TOKEN_A), 'credited_deposits.token_hash');
  eq(ledger?.sender_wallet, walletA, 'credited_deposits.sender_wallet');
  eq(dbPlayer(mainSqlite, TOKEN_A).lamports_remainder, 2000, 'lamports_remainder=2,000');

  const top2 = await call(checkTopupPost, makeCtx(mainEnv, { method: 'POST', path: '/api/check-topup', token: TOKEN_A, body: {} }));
  eq(top2.status, 200, 'second check-topup -> 200');
  eq(top2.json?.newlyCreditedTxs, 0, 'second check-topup does not double-credit');
  eq(top2.json?.newlyCreditedLamports, 0, 'second check-topup newlyCreditedLamports=0');
  deepEq(top2.json?.matchedSigs, [], 'second check-topup matchedSigs=[]');
  eq(top2.json?.player?.txCredits, 3868, 'txCredits unchanged at 3,868');

  // Concurrent check-topup on the same new deposit must credit exactly once.
  const dep2 = await mainMock.addDeposit(senderA, 5000, { blockTime: now, variant: 'objects', label: 'deposit-2' });
  const [c1, c2] = await Promise.all([
    call(checkTopupPost, makeCtx(mainEnv, { method: 'POST', path: '/api/check-topup', token: TOKEN_A, body: {} })),
    call(checkTopupPost, makeCtx(mainEnv, { method: 'POST', path: '/api/check-topup', token: TOKEN_A, body: {} })),
  ]);
  eq(c1.status, 200, 'concurrent topup 1 -> 200');
  eq(c2.status, 200, 'concurrent topup 2 -> 200');
  eq((c1.json?.newlyCreditedTxs || 0) + (c2.json?.newlyCreditedTxs || 0), 1, 'concurrent topup credits exactly 1 tx total');
  const matchedUnion = new Set([...(c1.json?.matchedSigs || []), ...(c2.json?.matchedSigs || [])]);
  deepEq([...matchedUnion], [dep2.signature], 'concurrent topup matched the deposit exactly once');
  eq(dbPlayer(mainSqlite, TOKEN_A).tx_credits, 3869, 'db tx_credits=3,869 after concurrent deposit');
  eq(dbPlayer(mainSqlite, TOKEN_A).lamports_remainder, 2000, 'remainder back to 2,000 after +5,000 deposit');

  // Wallet recovery: another session gets 409 unless it signs the exact recovery message.
  const c409 = await call(registerWalletPost, makeCtx(mainEnv, {
    method: 'POST', path: '/api/register-wallet', token: TOKEN_C, ip: IP_C, body: { senderWallet: walletA },
  }));
  eq(c409.status, 409, 'linked wallet from another session -> 409');
  eq(c409.json?.ok, false, '409 ok=false');
  eq(c409.json?.error, WALLET_LINKED_ERROR, '409 exact wallet-linked message');

  const nowR = Math.floor(Date.now() / 1000);
  const recoverMsg = (ts) => new TextEncoder().encode(`gameboy.hrmt.cc recover ${walletA} ${ts}`);
  const signRecover = async (ts) => toBase64(new Uint8Array(await crypto.subtle.sign('Ed25519', senderA.privateKey, recoverMsg(ts))));

  const badSig = await call(registerWalletPost, makeCtx(mainEnv, {
    method: 'POST', path: '/api/register-wallet', token: TOKEN_C, ip: IP_C,
    body: { senderWallet: walletA, recoverSignatureBase64: toBase64(new Uint8Array(64)), recoverTimestamp: nowR },
  }));
  eq(badSig.status, 409, 'invalid recovery signature -> 409');

  const oldTs = nowR - 301;
  const expired = await call(registerWalletPost, makeCtx(mainEnv, {
    method: 'POST', path: '/api/register-wallet', token: TOKEN_C, ip: IP_C,
    body: { senderWallet: walletA, recoverSignatureBase64: await signRecover(oldTs), recoverTimestamp: oldTs },
  }));
  eq(expired.status, 409, 'expired recovery timestamp -> 409');

  const stringTs = await call(registerWalletPost, makeCtx(mainEnv, {
    method: 'POST', path: '/api/register-wallet', token: TOKEN_C, ip: IP_C,
    body: { senderWallet: walletA, recoverSignatureBase64: await signRecover(nowR), recoverTimestamp: String(nowR) },
  }));
  eq(stringTs.status, 409, 'non-integer recoveryTimestamp -> 409');

  const goodSig = await signRecover(nowR);
  const recovered = await call(registerWalletPost, makeCtx(mainEnv, {
    method: 'POST', path: '/api/register-wallet', token: TOKEN_C, ip: IP_C,
    body: { senderWallet: walletA, recoverSignatureBase64: goodSig, recoverTimestamp: nowR },
  }));
  eq(recovered.status, 200, 'valid Ed25519 recovery -> 200');
  eq(recovered.json?.player?.senderWallet, walletA, 'recovered player.senderWallet');
  eq(recovered.json?.player?.displayName, 'hermit', 'recovered player.displayName');
  eq(recovered.json?.player?.txCredits, 3869, 'recovered player.txCredits=3,869');
  eq(recovered.json?.player?.lamportsDeposited, 19_347_000, 'recovered player.lamportsDeposited=19,347,000');
  eq(recovered.json?.player?.bestScore, 12450, 'recovered player.bestScore preserved');
  eq(recovered.json?.player?.freeState, 2, 'recovered player.freeState=2');
  eq(recovered.json?.player?.canPlay, true, 'recovered player.canPlay=true');
  eq(recovered.json?.player?.activeSlotPubkey, null, 'recovered player has no active lease after Game Over');

  eq(dbPlayer(mainSqlite, TOKEN_A), undefined, 'old token row removed after rotation');
  eq(dbPlayer(mainSqlite, TOKEN_C)?.sender_wallet, walletA, 'new token row owns wallet');
  eq(dbSlot(mainSqlite, 0).leased_by, null, 'slot0 stays free after rotation (released on Game Over)');

  // Old browser session is now a brand-new player (same IP still claimed -> cannot free-play).
  const oldStatus = await call(statusGet, makeCtx(mainEnv, { path: '/api/status', token: TOKEN_A, ip: IP_A }));
  eq(oldStatus.json?.player?.senderWallet, null, 'old session has no wallet after rotation');
  eq(oldStatus.json?.player?.txCredits, 0, 'old session has no credits after rotation');
  eq(oldStatus.json?.player?.canPlay, false, 'old session cannot free-play (IP already claimed)');

  // Recovered session plays with paid credits: boot + step(frames) + multi-frame step.
  const paidFramesScript = [
    (s) => writeTetrisState(s, { score: [0x00, 0x00, 0x00], lines: [0x00, 0x00], level: 0x00, hramC0: 0x00, ffe1: 0x01 }),
    (s) => writeTetrisState(s, { score: [0x00, 0x00, 0x00], lines: [0x00, 0x00], level: 0x00, hramC0: 0x00, ffe1: 0x01 }),
    (s) => writeTetrisState(s, { score: [0x00, 0x00, 0x00], lines: [0x00, 0x00], level: 0x00, hramC0: 0x00, ffe1: 0x01 }),
  ];
  setMainScript(paidFramesScript);
  const paidBoot = await call(bootPost, makeCtx(mainEnv, {
    method: 'POST', path: '/api/boot', token: TOKEN_C, ip: IP_C, body: { cartId: 'tetris' },
  }));
  eq(paidBoot.status, 200, 'paid boot -> 200');
  eq(paidBoot.json?.slotPubkey, SLOT0, 'paid boot claims free slot0');
  eq(paidBoot.json?.poolAvailable, 4, 'paid boot poolAvailable=4');
  eq(paidBoot.json?.player?.displayName, 'hermit', 'paid boot keeps registered displayName');
  eq(paidBoot.json?.player?.txCredits, 3868, 'paid boot consumes 1 credit -> 3,868');
  eq(paidBoot.json?.player?.freeState, 2, 'paid boot leaves freeState=2');
  eq(paidBoot.json?.player?.freeTxsLeft, 0, 'paid boot leaves freeTxsLeft=0');
  eq(paidBoot.json?.bootSignatures?.length, 2, 'paid boot returns 2 bootSignatures');
  eq(parseStateAccount(fromBase64(paidBoot.json?.stateBase64 || '')).frameCount, 7, 'paid boot advances 7 frames for 1 credit');

  const paidStep = await call(stepPost, makeCtx(mainEnv, {
    method: 'POST', path: '/api/step', token: TOKEN_C, ip: IP_C,
    body: { slotPubkey: SLOT0, frames: [{ joypadMask: 0x10, maxInsns: 25000, renderPpu: 1 }] },
  }));
  eq(paidStep.status, 200, 'paid step -> 200');
  eq(paidStep.json?.player?.txCredits, 3867, 'paid step consumes 1 credit -> 3,867');
  deepEq(paidStep.json?.tetris, { score: 0, lines: 0, level: 0, gameOver: false, freeRunJustEnded: false, runBestScore: 0 }, 'paid non-gameplay step tetris metrics');
  eq(dbSlot(mainSqlite, 0).leased_by, sha256Hex(TOKEN_C), 'paid step keeps slot0 leased (no idle release)');

  const frameBeforeMulti = parseStateAccount(fromBase64(paidStep.json?.stateBase64 || '')).frameCount;
  setMainScript(paidFramesScript);
  const multi = await call(stepPost, makeCtx(mainEnv, {
    method: 'POST', path: '/api/step', token: TOKEN_C, ip: IP_C,
    body: { slotPubkey: SLOT0, frames: [
      { joypadMask: 0, maxInsns: 17000, renderPpu: 0 },
      { joypadMask: 0, maxInsns: 16500, renderPpu: 0 },
      { joypadMask: 0, maxInsns: 16000, renderPpu: 0 },
    ] },
  }));
  eq(multi.status, 200, 'multi-frame step -> 200');
  eq(multi.json?.ok, true, 'multi-frame ok=true');
  eq(multi.json?.player?.txCredits, 3866, 'multi-frame step costs 1 credit -> 3,866');
  const multiState = parseStateAccount(fromBase64(multi.json?.stateBase64 || ''));
  eq(multiState.frameCount, frameBeforeMulti + 3, 'multi-frame step advanced 3 frames in 1 tx');
  eq(multiState.romPubkey, TETRIS_ROM_PUBKEY, 'multi-frame state pins TETRIS_ROM_PUBKEY');
  const multiTx = mainMock.sentTxs[mainMock.sentTxs.length - 1];
  eq(multiTx.instructions.length, 4, 'multi-frame tx has 4 instructions (CU + 3 StepFrame)');
  eq(readU32LE(multiTx.instructions[0].data, 1), 1_400_000, 'multi-frame tx cuLimit=1,400,000');
  deepEq([...multiTx.instructions[1].data], [2, 0, 17000 & 0xff, (17000 >> 8) & 0xff, 0], 'multi-frame ix0 StepFrame data');
  deepEq([...multiTx.instructions[2].data], [2, 0, 16500 & 0xff, (16500 >> 8) & 0xff, 0], 'multi-frame ix1 StepFrame data');
  deepEq([...multiTx.instructions[3].data], [2, 0, 16000 & 0xff, (16000 >> 8) & 0xff, 0], 'multi-frame ix2 StepFrame data');
  eq(multiTx.header.numRequiredSignatures, 1, 'multi-frame tx has 1 signer');

  // Remainder carry across deposits + v0 loadedAddresses + object accountKeys normalization.
  const dep3 = await mainMock.addDeposit(senderA, 1_234_567, { blockTime: now, variant: 'objects', label: 'deposit-3' });
  const top3 = await call(checkTopupPost, makeCtx(mainEnv, { method: 'POST', path: '/api/check-topup', token: TOKEN_C, body: {} }));
  eq(top3.json?.newlyCreditedTxs, 247, 'remainder carry: (2000 + 1,234,567) / 5000 = 247 credits');
  eq(top3.json?.newlyCreditedLamports, 1_234_567, 'deposit-3 lamports credited');
  deepEq(top3.json?.matchedSigs, [dep3.signature], 'object-format accountKeys deposit matched');
  eq(top3.json?.player?.txCredits, 3866 + 247, 'txCredits=4,113 after deposit-3');
  eq(dbPlayer(mainSqlite, TOKEN_C).lamports_remainder, 1567, 'remainder=1,567 after deposit-3');

  const dep4 = await mainMock.addDeposit(senderA, 3000, { blockTime: now, variant: 'loaded', label: 'deposit-4' });
  const top4 = await call(checkTopupPost, makeCtx(mainEnv, { method: 'POST', path: '/api/check-topup', token: TOKEN_C, body: {} }));
  eq(top4.json?.newlyCreditedTxs, 0, 'deposit-4 adds 0 credits (1,567 + 3,000 = 4,567)');
  eq(top4.json?.newlyCreditedLamports, 3000, 'deposit-4 lamports counted');
  deepEq(top4.json?.matchedSigs, [dep4.signature], 'v0 loadedAddresses deposit matched');
  eq(dbPlayer(mainSqlite, TOKEN_C).lamports_remainder, 4567, 'remainder=4,567 after deposit-4');
  eq(top4.json?.player?.txCredits, 4113, 'txCredits still 4,113 after deposit-4');

  const dep5 = await mainMock.addDeposit(senderA, 433, { blockTime: now, variant: 'strings', label: 'deposit-5' });
  const top5 = await call(checkTopupPost, makeCtx(mainEnv, { method: 'POST', path: '/api/check-topup', token: TOKEN_C, body: {} }));
  eq(top5.json?.newlyCreditedTxs, 1, 'deposit-5 completes 5,000 lamports -> 1 credit');
  deepEq(top5.json?.matchedSigs, [dep5.signature], 'deposit-5 matched');
  eq(top5.json?.player?.txCredits, 4114, 'txCredits=4,114 after deposit-5');
  eq(dbPlayer(mainSqlite, TOKEN_C).lamports_remainder, 0, 'remainder=0 after deposit-5');
  eq(top5.json?.player?.lamportsDeposited, 19_347_000 + 1_234_567 + 3000 + 433, 'lamportsDeposited sums all credited deposits');

  // Step validation: every invalid request is 400/409 and never touches credits.
  const creditsBeforeInvalid = dbPlayer(mainSqlite, TOKEN_C).tx_credits;
  const invalidSteps = [
    ['empty frames', { slotPubkey: SLOT0, frames: [] }, 400],
    ['17 frames', { slotPubkey: SLOT0, frames: Array.from({ length: 17 }, () => ({ maxInsns: 1000 })) }, 400],
    ['frames not array', { slotPubkey: SLOT0, frames: { 0: { maxInsns: 1000 } } }, 400],
    ['signBurst removed', { slotPubkey: SLOT0, signBurst: [{ ix0Insns: 1000, ix1Insns: 1000 }] }, 400],
    ['maxInsns 0', { slotPubkey: SLOT0, frames: [{ maxInsns: 0 }] }, 400],
    ['maxInsns 65536', { slotPubkey: SLOT0, frames: [{ maxInsns: 65536 }] }, 400],
    ['joypadMask 256', { slotPubkey: SLOT0, frames: [{ joypadMask: 256, maxInsns: 1000 }] }, 400],
    ['renderPpu 2', { slotPubkey: SLOT0, frames: [{ maxInsns: 1000, renderPpu: 2 }] }, 400],
    ['cuLimit 49999', { slotPubkey: SLOT0, frames: [{ maxInsns: 1000 }], cuLimit: 49_999 }, 400],
    ['cuLimit 1400001', { slotPubkey: SLOT0, frames: [{ maxInsns: 1000 }], cuLimit: 1_400_001 }, 400],
    ['bad slot pubkey', { slotPubkey: 'nope', frames: [{ maxInsns: 1000 }] }, 400],
    ['unknown slot', { slotPubkey: slotPubkeyFor(5), frames: [{ maxInsns: 1000 }] }, 409],
  ];
  for (const [label, body, expectedStatus] of invalidSteps) {
    const res = await call(stepPost, makeCtx(mainEnv, { method: 'POST', path: '/api/step', token: TOKEN_C, ip: IP_C, body }));
    eq(res.status, expectedStatus, `step invalid (${label}) -> ${expectedStatus}`);
  }
  eq(dbPlayer(mainSqlite, TOKEN_C).tx_credits, creditsBeforeInvalid, 'invalid steps never deduct credits');

  const otherLease = await call(stepPost, makeCtx(mainEnv, {
    method: 'POST', path: '/api/step', token: TOKEN_B, ip: IP_B,
    body: { slotPubkey: SLOT0, frames: [{ maxInsns: 1000 }] },
  }));
  eq(otherLease.status, 409, 'step on another session cabinet -> 409');

  // Unclaimed expired heartbeat does NOT kick the owner: stepping refreshes heartbeat to now + 180s.
  mainSqlite.prepare('UPDATE pool_slots SET lease_expires_at = 1 WHERE slot_id = 0').run();
  setMainScript([(s) => writeTetrisState(s, { score: [0, 0, 0], lines: [0, 0], level: 0, hramC0: 0, ffe1: 1 })]);
  const staleLeaseStep = await call(stepPost, makeCtx(mainEnv, {
    method: 'POST', path: '/api/step', token: TOKEN_C, ip: IP_C,
    body: { slotPubkey: SLOT0, frames: [{ maxInsns: 1000 }] },
  }));
  eq(staleLeaseStep.status, 200, 'step works on unclaimed expired heartbeat and refreshes it');
  eq(staleLeaseStep.json?.player?.txCredits, 4113, 'stale-lease step consumes 1 credit -> 4,113');
  eq(staleLeaseStep.json?.poolAvailable, 4, 'refreshed heartbeat marks slot occupied in poolAvailable');
  check(dbSlot(mainSqlite, 0).lease_expires_at > Math.floor(Date.now() / 1000) + 100, 'step refreshed lease_expires_at');

  // RPC failure during boot refunds the credit and releases the slot.
  mainMock.failNextSend = { code: -32002, message: 'Transaction simulation failed: Error processing Instruction 1' };
  const failedBoot = await call(bootPost, makeCtx(mainEnv, {
    method: 'POST', path: '/api/boot', token: TOKEN_C, ip: IP_C, body: { cartId: 'tetris' },
  }));
  eq(failedBoot.status, 502, 'RPC failure during boot -> 502');
  eq(failedBoot.json?.ok, false, 'failed boot ok=false');
  eq(failedBoot.json?.error, 'Solana transaction failed; your game allowance was not charged.', 'failed boot returns human-legible refund message');
  eq(failedBoot.json?.bootSignatures, undefined, 'failed boot returns no bootSignatures');
  eq(dbPlayer(mainSqlite, TOKEN_C).tx_credits, 4113, 'failed boot refunds credit');
  eq(dbSlot(mainSqlite, 0).leased_by, null, 'failed boot releases slot');
});

await section('6. leaderboard ordering + tie-break', async () => {
  const walletB = senderB.pubkey;
  const regB = await call(registerWalletPost, makeCtx(mainEnv, {
    method: 'POST', path: '/api/register-wallet', token: TOKEN_B, ip: IP_B,
    body: { senderWallet: walletB, displayName: 'bob' },
  }));
  eq(regB.status, 200, 'B register wallet -> 200');
  eq(regB.json?.player?.freeState, 2, 'B remains freeState=2');

  const depB = await mainMock.addDeposit(senderB, 10_000, { blockTime: Math.floor(Date.now() / 1000), label: 'deposit-B' });
  const topB = await call(checkTopupPost, makeCtx(mainEnv, { method: 'POST', path: '/api/check-topup', token: TOKEN_B, body: {} }));
  eq(topB.status, 200, 'B check-topup -> 200');
  deepEq(topB.json?.matchedSigs, [depB.signature], 'B deposit matched');
  eq(topB.json?.player?.txCredits, 2, 'B has 2 credits');

  // B boots on its own IP and steps 2 frames in one tx with score 20,000.
  setMainScript([
    (s) => writeTetrisState(s, { score: [0, 0, 0], lines: [0, 0], level: 0, hramC0: 0x37, ffe1: 1 }),
    (s) => writeTetrisState(s, { score: [0x00, 0x00, 0x02], lines: [0x30, 0x00], level: 0x03, hramC0: 0x37, ffe1: 0x00 }),
  ]);
  const bootB = await call(bootPost, makeCtx(mainEnv, {
    method: 'POST', path: '/api/boot', token: TOKEN_B, ip: IP_B, body: { cartId: 'tetris' },
  }));
  eq(bootB.status, 200, 'B paid boot -> 200');
  eq(bootB.json?.player?.txCredits, 1, 'B credit after boot -> 1');
  eq(bootB.json?.bootSignatures?.length, 2, 'B paid boot fast-forwards in 2 txs');
  eq(parseStateAccount(fromBase64(bootB.json?.stateBase64 || '')).frameCount, 7, 'B paid boot advances 7 frames for 1 credit');
  const slotB = bootB.json?.slotPubkey;
  const stepB = await call(stepPost, makeCtx(mainEnv, {
    method: 'POST', path: '/api/step', token: TOKEN_B, ip: IP_B,
    body: { slotPubkey: slotB, frames: [{ joypadMask: 0, maxInsns: 25000, renderPpu: 1 }, { joypadMask: 0, maxInsns: 25000, renderPpu: 1 }] },
  }));
  eq(stepB.status, 200, 'B multi-frame step -> 200');
  deepEq(stepB.json?.tetris, { score: 20000, lines: 30, level: 3, gameOver: false, freeRunJustEnded: false, runBestScore: 20000 }, 'B tetris metrics 20,000/30/3');
  eq(stepB.json?.player?.txCredits, 0, 'B multi-frame step costs 1 credit (2 frames in 1 tx) -> 0');
  eq(stepB.json?.player?.bestScore, 20000, 'B bestScore=20,000');
  const txB = mainMock.sentTxs[mainMock.sentTxs.length - 1];
  eq(txB.instructions.length, 3, 'B multi-frame tx has 3 instructions (CU + 2 StepFrame)');
  eq(txB.header.numRequiredSignatures, 1, 'B multi-frame tx has 1 signer');

  const lb = await call(leaderboardGet, makeCtx(mainEnv, { path: '/api/leaderboard' }));
  const entries = lb.json?.entries || [];
  eq(entries.length, 2, 'leaderboard has 2 entries');
  eq(entries[0]?.rank, 1, '#1 rank');
  eq(entries[0]?.displayName, 'bob', '#1 displayName bob');
  eq(entries[0]?.score, 20000, '#1 score 20,000');
  eq(entries[0]?.walletShort, shortWallet(walletB), '#1 walletShort');
  eq(entries[0]?.senderWallet, walletB, '#1 senderWallet');
  eq(entries[0]?.txSig, stepB.json?.signature, '#1 txSig = B step signature');
  eq(entries[0]?.statePubkey, slotB, '#1 statePubkey = B slot');
  check(typeof entries[0]?.updatedAt === 'number' && entries[0].updatedAt > 0, '#1 updatedAt timestamp');
  eq(entries[1]?.rank, 2, '#2 rank');
  eq(entries[1]?.displayName, 'hermit', '#2 displayName hermit (recovered player)');
  eq(entries[1]?.score, 12450, '#2 score 12,450');
  eq(entries[1]?.senderWallet, senderA.pubkey, '#2 senderWallet = recovered wallet A');
  eq(entries[1]?.txSig, sigStepGameplay, '#2 txSig = original gameplay signature');
  eq(entries[1]?.statePubkey, SLOT0, '#2 statePubkey = slot0');

  // Tie on score -> earlier updated_at ranks first.
  const tokenCHash = sha256Hex(TOKEN_C);
  const oldTime = entries[1].updatedAt - 10;
  mainSqlite.prepare('UPDATE players SET best_score = 20000, updated_at = ? WHERE token_hash = ?').run(oldTime, tokenCHash);
  const lbTie = await call(leaderboardGet, makeCtx(mainEnv, { path: '/api/leaderboard' }));
  eq(lbTie.json?.entries?.[0]?.displayName, 'hermit', 'tie-break: earlier updated_at ranks #1');
  eq(lbTie.json?.entries?.[1]?.displayName, 'bob', 'tie-break: later updated_at ranks #2');
  mainSqlite.prepare('UPDATE players SET best_score = 12450, updated_at = ? WHERE token_hash = ?').run(entries[1].updatedAt, tokenCHash);

  // Paid run out of credits mid-run -> 402 NEED_TOPUP immediately releases the cabinet.
  eq(dbPlayer(mainSqlite, TOKEN_B).tx_credits, 0, 'B has 0 credits before out-of-credits step');
  const bSlotBefore = mainSqlite.prepare('SELECT * FROM pool_slots WHERE state_pubkey = ?').get(slotB);
  eq(bSlotBefore.leased_by, sha256Hex(TOKEN_B), 'B slot leased before 402');
  const txCountBefore402 = mainMock.sentTxs.length;
  const midRun402 = await call(stepPost, makeCtx(mainEnv, {
    method: 'POST', path: '/api/step', token: TOKEN_B, ip: IP_B,
    body: { slotPubkey: slotB, frames: [{ joypadMask: 0, maxInsns: 25000, renderPpu: 1 }] },
  }));
  eq(midRun402.status, 402, 'mid-run out of credits -> 402');
  eq(midRun402.json?.ok, false, '402 ok=false');
  eq(midRun402.json?.code, 'NEED_TOPUP', 'mid-run 402 code=NEED_TOPUP');
  eq(midRun402.json?.error, 'Out of games. Send SOL to Compete… and click Check Deposit to add more games.', 'mid-run 402 exact out-of-games message');
  eq(mainMock.sentTxs.length, txCountBefore402, '402 sends no tx');
  eq(midRun402.json?.poolAvailable, 5, '402 response carries live poolAvailable=5 (cabinet released)');
  eq(midRun402.json?.player?.activeSlotPubkey, null, '402 response player has no active cabinet');
  eq(midRun402.json?.player?.txCredits, 0, '402 response player txCredits=0');
  const freedSlot = mainSqlite.prepare('SELECT * FROM pool_slots WHERE state_pubkey = ?').get(slotB);
  eq(freedSlot.leased_by, null, 'out-of-credits releases slot (leased_by=null)');
  eq(freedSlot.cart_id, null, 'out-of-credits clears slot cart_id');
  eq(freedSlot.lease_expires_at, 0, 'out-of-credits sets lease_expires_at=0');
  eq(freedSlot.in_game_seen, 0, 'out-of-credits resets in_game_seen');
  eq(freedSlot.run_best_score, 0, 'out-of-credits resets run_best_score');
  eq(freedSlot.run_best_lines, 0, 'out-of-credits resets run_best_lines');
  eq(freedSlot.run_best_level, 0, 'out-of-credits resets run_best_level');
  eq(freedSlot.last_tx_sig, null, 'out-of-credits clears slot last_tx_sig');
});

// ===========================================================================
// 7. 5-cabinet pool exhaustion, no idle auto-expiry, explicit release, free ceiling
// ===========================================================================
await section('7. 5-cabinet pool, no idle unlock, release, free ceiling', async () => {
  const E = freshEnv({ poolSize: 5 });
  E.mock.onStep = () => {};
  const tokens = Array.from({ length: 6 }, (_, i) => `${String(i + 1).padStart(2, '0')}${'f'.repeat(62)}`);

  for (let i = 0; i < 5; i++) {
    const r = await call(bootPost, makeCtx(E.env, {
      method: 'POST', path: '/api/boot', token: tokens[i], ip: `198.51.100.${i + 1}`, body: { displayName: `p${i}` },
    }));
    eq(r.status, 200, `pool fill boot ${i} -> 200`);
    eq(r.json?.slotPubkey, slotPubkeyFor(i), `pool fill boot ${i} claims slot ${i}`);
    eq(r.json?.player?.freeState, 1, `pool fill boot ${i} freeState=1`);
    eq(r.json?.poolAvailable, 4 - i, `pool fill boot ${i} poolAvailable=${4 - i}`);
  }

  const st0 = await call(statusGet, makeCtx(E.env, { path: '/api/status', token: tokens[0], ip: '198.51.100.1' }));
  eq(st0.json?.poolTotal, 5, 'poolTotal=5');
  eq(st0.json?.poolAvailable, 0, 'poolAvailable=0 when all 5 leased');
  eq(st0.json?.player?.activeSlotPubkey, slotPubkeyFor(0), 'token0 activeSlotPubkey=slot0');

  const busy = await call(bootPost, makeCtx(E.env, {
    method: 'POST', path: '/api/boot', token: tokens[5], ip: '198.51.100.6', body: { displayName: 'p5' },
  }));
  eq(busy.status, 503, 'boot with all 5 cabinets leased -> 503');
  eq(busy.json?.ok, false, 'POOL_BUSY ok=false');
  eq(busy.json?.code, 'POOL_BUSY', 'POOL_BUSY code');
  eq(busy.json?.error, POOL_BUSY_ERROR, 'POOL_BUSY exact message');
  const busyRow = dbPlayer(E.sqlite, tokens[5]);
  eq(busyRow.free_state, 0, 'POOL_BUSY does not consume freeState');
  eq(busyRow.free_txs_used, 0, 'POOL_BUSY does not consume free txs');
  eq(E.sqlite.prepare('SELECT COUNT(*) AS n FROM ip_free_claims').get().n, 5, 'POOL_BUSY does not claim IP');
  eq(E.sqlite.prepare('SELECT COUNT(*) AS n FROM ip_free_claims WHERE ip_hash = ?').get(sha256Hex('198.51.100.6' + 'test-salt')).n, 0, 'IP 6 unclaimed after POOL_BUSY');

  // Live heartbeat (lease_expires_at in the future) is never stolen; expired dead-tab (<= now)
  // still lets the original owner resume if unclaimed, AND is reclaimable when all 5 slots are full.
  E.sqlite.prepare('UPDATE pool_slots SET lease_expires_at = 1 WHERE slot_id = 2').run();
  const stDead = await call(statusGet, makeCtx(E.env, { path: '/api/status', token: tokens[0], ip: '198.51.100.1' }));
  eq(stDead.json?.poolAvailable, 1, '3-min dead-tab slot counts as available in status');
  // Original owner wakes up before anyone else boots -> seamless resume + heartbeat refreshed!
  const ownerStep = await call(stepPost, makeCtx(E.env, {
    method: 'POST', path: '/api/step', token: tokens[2], ip: '198.51.100.3',
    body: { slotPubkey: slotPubkeyFor(2), frames: [{ maxInsns: 1000 }] },
  }));
  eq(ownerStep.status, 200, 'owner can seamlessly resume unclaimed expired slot');
  eq(ownerStep.json?.poolAvailable, 0, 'resumed slot refreshes heartbeat -> poolAvailable back to 0');
  const blockedWhileLive = await call(bootPost, makeCtx(E.env, {
    method: 'POST', path: '/api/boot', token: tokens[5], ip: '198.51.100.6', body: { displayName: 'p5' },
  }));
  eq(blockedWhileLive.status, 503, 'refreshed live slot cannot be stolen by 6th player');

  // Now simulate slot 4 crashing for >3 minutes while slots 0..3 are active:
  // 6th player reclaims dead slot 4, and if slot 4's dead tab wakes up later it gets 409.
  const token6 = `07${'f'.repeat(62)}`;
  E.sqlite.prepare('UPDATE pool_slots SET lease_expires_at = 1, in_game_seen = 1, run_best_score = 9000 WHERE slot_id = 4').run();
  const reclaimDead = await call(bootPost, makeCtx(E.env, {
    method: 'POST', path: '/api/boot', token: token6, ip: '198.51.100.7', body: { displayName: 'p6' },
  }));
  eq(reclaimDead.status, 200, '6th player reclaims 3-min crashed slot 4 -> 200');
  eq(reclaimDead.json?.slotPubkey, slotPubkeyFor(4), 'reclaimed slot is dead slot 4 (live slots 0..3 untouched)');
  eq(reclaimDead.json?.poolAvailable, 0, 'after reclaiming dead slot 4, poolAvailable=0');
  const reclaimedRow = dbSlot(E.sqlite, 4);
  eq(reclaimedRow.leased_by, sha256Hex(token6), 'slot 4 now leased by token6');
  eq(reclaimedRow.in_game_seen, 0, 'reclaiming dead slot resets in_game_seen=0');
  eq(reclaimedRow.run_best_score, 0, 'reclaiming dead slot resets run_best_score=0');
  check(reclaimedRow.lease_expires_at > Math.floor(Date.now() / 1000) + 100, 'reclaimed slot gets fresh 3-min heartbeat');
  const zombieStep = await call(stepPost, makeCtx(E.env, {
    method: 'POST', path: '/api/step', token: tokens[4], ip: '198.51.100.5',
    body: { slotPubkey: slotPubkeyFor(4), frames: [{ maxInsns: 1000 }] },
  }));
  eq(zombieStep.status, 409, 'crashed tab waking up after reclamation gets clean 409');

  // Explicit POST /api/release (Bearer) frees slot 2; even if slot 0's heartbeat is also expired,
  // truly empty slots (leased_by IS NULL) are always allocated ahead of expired dead-tab slots!
  E.sqlite.prepare('UPDATE pool_slots SET lease_expires_at = 1 WHERE slot_id = 0').run();
  const lastSigBeforeRelease = dbSlot(E.sqlite, 2).last_tx_sig;
  check(typeof lastSigBeforeRelease === 'string' && lastSigBeforeRelease.length > 0, 'slot2 records last_tx_sig before release');
  const rel = await call(releasePost, makeCtx(E.env, {
    method: 'POST', path: '/api/release', token: tokens[2], ip: '198.51.100.3', body: {},
  }));
  eq(rel.status, 200, 'Bearer release -> 200');
  eq(rel.json?.ok, true, 'release ok=true');
  eq(rel.json?.released, true, 'release released=true');
  eq(rel.json?.poolAvailable, 2, 'release poolAvailable=2 (empty slot 2 + expired slot 0)');
  eq(rel.json?.player?.activeSlotPubkey, null, 'release player.activeSlotPubkey=null');
  const relSlot = dbSlot(E.sqlite, 2);
  eq(relSlot.leased_by, null, 'release clears leased_by');
  eq(relSlot.cart_id, null, 'release clears cart_id');
  eq(relSlot.lease_expires_at, 0, 'release resets lease_expires_at');
  eq(relSlot.in_game_seen, 0, 'release resets in_game_seen');
  eq(relSlot.run_best_score, 0, 'release resets run_best_score');
  eq(relSlot.last_tx_sig, lastSigBeforeRelease, 'release keeps last_tx_sig audit trail');
  const relAgain = await call(releasePost, makeCtx(E.env, {
    method: 'POST', path: '/api/release', token: tokens[2], ip: '198.51.100.3', body: {},
  }));
  eq(relAgain.status, 200, 'second release -> 200');
  eq(relAgain.json?.released, false, 'second release released=false');

  const fill = await call(bootPost, makeCtx(E.env, {
    method: 'POST', path: '/api/boot', token: tokens[5], ip: '198.51.100.6', body: { displayName: 'p5' },
  }));
  eq(fill.status, 200, 'boot after explicit release -> 200');
  eq(fill.json?.slotPubkey, slotPubkeyFor(2), 'empty slot 2 allocated ahead of lower-numbered expired slot 0');
  eq(dbSlot(E.sqlite, 0).leased_by, sha256Hex(tokens[0]), 'expired slot 0 untouched while empty slot 2 was available');
  eq(fill.json?.player?.freeState, 1, 'released-slot boot starts free run');
  const oldOwnerStep = await call(stepPost, makeCtx(E.env, {
    method: 'POST', path: '/api/step', token: tokens[2], ip: '198.51.100.3',
    body: { slotPubkey: slotPubkeyFor(2), frames: [{ maxInsns: 1000 }] },
  }));
  eq(oldOwnerStep.status, 409, 'previous owner step on released slot -> 409');

  // Booting again reuses the caller's own slot and burns the next free tx.
  const reuse = await call(bootPost, makeCtx(E.env, {
    method: 'POST', path: '/api/boot', token: tokens[0], ip: '198.51.100.1', body: { cartId: 'tetris' },
  }));
  eq(reuse.status, 200, 'repeat boot reuses own slot -> 200');
  eq(reuse.json?.slotPubkey, slotPubkeyFor(0), 'repeat boot reuses slot 0');
  eq(reuse.json?.player?.freeTxsLeft, 358, 'repeat boot burns second free tx -> 358 left');
  eq(dbSlot(E.sqlite, 0).cart_id, 'tetris', 'reused slot keeps cart_id=tetris');

  // Tetris-only: clear-signing cartridges rejected before allowance/slot mutations.
  const signerBoot = await call(bootPost, makeCtx(E.env, {
    method: 'POST', path: '/api/boot', token: tokens[0], ip: '198.51.100.1', body: { cartId: 'v2_pq' },
  }));
  eq(signerBoot.status, 400, 'boot v2_pq rejected -> 400');
  eq(signerBoot.json?.error, TETRIS_ONLY_ERROR, 'boot v2_pq exact Tetris-only message');
  eq(dbPlayer(E.sqlite, tokens[0]).free_txs_used, 2, 'rejected v2_pq boot consumes no free tx');
  eq(dbSlot(E.sqlite, 0).leased_by, sha256Hex(tokens[0]), 'rejected v2_pq boot keeps slot0 lease');

  // Free tx ceiling: 359 used -> boot uses #360 -> next boot is 402 and freeState=2.
  const hash0 = sha256Hex(tokens[0]);
  E.sqlite.prepare('UPDATE players SET free_txs_used = 359 WHERE token_hash = ?').run(hash0);
  const lastFree = await call(bootPost, makeCtx(E.env, {
    method: 'POST', path: '/api/boot', token: tokens[0], ip: '198.51.100.1', body: { cartId: 'tetris' },
  }));
  eq(lastFree.status, 200, 'boot at free_txs_used=359 -> 200 (tx #360)');
  eq(dbPlayer(E.sqlite, tokens[0]).free_txs_used, 360, 'free_txs_used=360');
  const overFree = await call(bootPost, makeCtx(E.env, {
    method: 'POST', path: '/api/boot', token: tokens[0], ip: '198.51.100.1', body: { cartId: 'tetris' },
  }));
  eq(overFree.status, 402, 'boot beyond 360 free txs -> 402');
  eq(overFree.json?.code, 'NEED_TOPUP', 'free ceiling code=NEED_TOPUP');
  eq(overFree.json?.error, FREE_ATTEMPT_OVER_ERROR, 'free ceiling exact message');
  eq(dbPlayer(E.sqlite, tokens[0]).free_state, 2, 'free ceiling sets free_state=2');

  // Step free-tx accounting and 402 release.
  const hash1 = sha256Hex(tokens[1]);
  const step1 = await call(stepPost, makeCtx(E.env, {
    method: 'POST', path: '/api/step', token: tokens[1], ip: '198.51.100.2',
    body: { slotPubkey: slotPubkeyFor(1), frames: [{ maxInsns: 1000 }] },
  }));
  eq(step1.status, 200, 'free step 1 tx -> 200');
  eq(dbPlayer(E.sqlite, tokens[1]).free_txs_used, 2, 'free_txs_used=2 after 1 boot + 1 step');
  E.sqlite.prepare('UPDATE players SET free_txs_used = 359 WHERE token_hash = ?').run(hash1);
  const oneMore = await call(stepPost, makeCtx(E.env, {
    method: 'POST', path: '/api/step', token: tokens[1], ip: '198.51.100.2',
    body: { slotPubkey: slotPubkeyFor(1), frames: [{ maxInsns: 1000 }] },
  }));
  eq(oneMore.status, 200, 'step fits remaining free tx (#360) -> 200');
  eq(dbPlayer(E.sqlite, tokens[1]).free_txs_used, 360, 'free_txs_used=360');
  const noneLeft = await call(stepPost, makeCtx(E.env, {
    method: 'POST', path: '/api/step', token: tokens[1], ip: '198.51.100.2',
    body: { slotPubkey: slotPubkeyFor(1), frames: [{ maxInsns: 1000 }] },
  }));
  eq(noneLeft.status, 402, 'step with 0 free txs left -> 402');
  eq(noneLeft.json?.code, 'NEED_TOPUP', 'step 0 left code=NEED_TOPUP');
  eq(noneLeft.json?.error, FREE_ATTEMPT_OVER_ERROR, 'step 0 left exact free-attempt-over message');
  eq(noneLeft.json?.poolAvailable, 1, 'step 402 releases slot1 -> poolAvailable=1 (slots 0/2/3/4 still leased)');
  eq(noneLeft.json?.player?.activeSlotPubkey, null, 'step 402 player view shows no active cabinet');
  eq(noneLeft.json?.player?.freeState, 2, 'step 402 player view freeState=2');
  eq(noneLeft.json?.player?.freeTxsLeft, 0, 'step 402 player view freeTxsLeft=0');
  eq(dbPlayer(E.sqlite, tokens[1]).free_state, 2, 'exhausted free run step sets free_state=2');
  const freeSlot = dbSlot(E.sqlite, 1);
  eq(freeSlot.leased_by, null, 'exhausted free run releases slot1');
  eq(freeSlot.cart_id, null, 'exhausted free run clears cart_id');
  eq(freeSlot.lease_expires_at, 0, 'exhausted free run resets lease_expires_at');
  eq(freeSlot.in_game_seen, 0, 'exhausted free run resets in_game_seen');
  eq(freeSlot.run_best_score, 0, 'exhausted free run resets run_best_score');

  // Failed boot during a fresh free run refunds the free tx and releases the slot.
  const E2 = freshEnv({ poolSize: 2 });
  E2.mock.onStep = () => {};
  E2.mock.failNextSend = { code: -32002, message: 'Transaction simulation failed: Error processing Instruction 1' };
  const failFree = await call(bootPost, makeCtx(E2.env, {
    method: 'POST', path: '/api/boot', token: tokens[0], ip: '198.51.100.1', body: { cartId: 'tetris', displayName: 'p0' },
  }));
  eq(failFree.status, 502, 'failed free boot -> 502');
  const freeRow = dbPlayer(E2.sqlite, tokens[0]);
  eq(freeRow.free_state, 1, 'failed free boot keeps free_state=1');
  eq(freeRow.free_txs_used, 0, 'failed free boot refunds free tx');
  eq(dbSlot(E2.sqlite, 0).leased_by, null, 'failed free boot releases slot');
  const retryFree = await call(bootPost, makeCtx(E2.env, {
    method: 'POST', path: '/api/boot', token: tokens[0], ip: '198.51.100.1', body: { cartId: 'tetris' },
  }));
  eq(retryFree.status, 200, 'retry after failed free boot -> 200');
  eq(retryFree.json?.player?.freeTxsLeft, 359, 'retry free boot burns exactly 1 tx');
});

// ===========================================================================
// 8. Tetris BCD parser + StateAcct parser unit edge cases
// ===========================================================================
await section('8. BCD + StateAcct parser edge cases', async () => {
  const make = () => new Uint8Array(STATE_SIZE);
  let s = make();
  // Boot HRAM zero-clear (hramC0=0x00, ffe1=0x00) must NOT falsely flag active gameplay!
  eq(parseTetrisMetrics(s).inActiveGameplay, false, 'boot HRAM zero-clear is not active gameplay');
  writeTetrisState(s, { score: [0x50, 0x24, 0x01], lines: [0x18, 0x00], level: 0x02, hramC0: 0x37, ffe1: 0x00 });
  deepEq(parseTetrisMetrics(s), { score: 12450, lines: 18, level: 2, hramC0: 0x37, ffe1: 0, inActiveGameplay: true, isGameOverScreen: false }, 'parse 12,450 / 18 / 2');

  s = make();
  writeTetrisState(s, { score: [0x99, 0x99, 0x99], lines: [0x99, 0x99], level: 0x15, hramC0: 0x01, ffe1: 0x04 });
  deepEq(parseTetrisMetrics(s), { score: 999999, lines: 9999, level: 15, hramC0: 1, ffe1: 4, inActiveGameplay: false, isGameOverScreen: true }, 'parse max 999,999 / 9,999 / 15');

  s = make();
  writeTetrisState(s, { score: [0x0a, 0x00, 0x00], lines: [0x18, 0x00], level: 0x02, hramC0: 0x00, ffe1: 0x00 });
  eq(parseTetrisMetrics(s).score, null, 'invalid score BCD nibble -> null');
  writeTetrisState(s, { score: [0x50, 0x24, 0x01], hramC0: 0x77 });
  const sentinel = parseTetrisMetrics(s);
  eq(sentinel.lines, 0, 'hramC0=0x77 forces lines=0');
  eq(sentinel.score, 12450, 'hramC0=0x77 still decodes score');
  writeTetrisState(s, { hramC0: 0x00, lines: [0x9a, 0x00] });
  eq(parseTetrisMetrics(s).lines, 0, 'invalid lines BCD nibble -> lines=0');
  writeTetrisState(s, { lines: [0x18, 0x00], level: 0x9a });
  eq(parseTetrisMetrics(s).level, 0x9a, 'non-BCD level byte returned raw');
  writeTetrisState(s, { level: 0x1a });
  eq(parseTetrisMetrics(s).level, 0x1a, 'level low nibble > 9 returned raw');

  throwsLike(() => parseTetrisMetrics(new Uint8Array(STATE_SIZE - 1)), /Invalid StateAcct length/, 'parseTetrisMetrics rejects short buffer');
  throwsLike(() => parseStateAccount(new Uint8Array(100)), /Invalid StateAcct length/, 'parseStateAccount rejects short buffer');
  throwsLike(() => parseStateAccount(new Uint8Array(COMPACT_STATE_SIZE - 1)), /Invalid StateAcct length/, 'parseStateAccount rejects buffer below 8,192 B');

  // Compact Zero-RLE StateAcct: pack/unpack header + 128..16800, omit OFF_FB, reject malformed RLE.
  {
    const full = make();
    full[5] = 0x5a;
    full[128] = 0xaa;
    full[131] = 0xbb;
    for (let off = 132; off < 432; off++) full[off] = 0x01;
    full[OFF_FB - 1] = 0xcc;
    full[OFF_FB + 10] = 0xde; // framebuffer must be omitted on-chain
    const packed = packCompactState(full, COMPACT_STATE_SIZE);
    eq(packed.length, COMPACT_STATE_SIZE, 'packCompactState returns 8,192 B');
    let headerDiffs = 0;
    for (let i = 0; i < 128; i++) if (packed[i] !== full[i]) headerDiffs++;
    eq(headerDiffs, 0, 'compact RLE preserves header bytes 0..128');
    const unpacked = unpackStateBytes(packed);
    eq(unpacked.length, STATE_SIZE, 'unpackStateBytes returns 22,560 B');
    eq(unpacked.wasCompact, true, 'compact unpack reports wasCompact=true');
    let preFbDiffs = 0;
    for (let i = 0; i < OFF_FB; i++) if (unpacked[i] !== full[i]) preFbDiffs++;
    eq(preFbDiffs, 0, 'compact RLE round-trips bytes 0..16800 exactly');
    eq(unpacked[OFF_FB + 10], 0, 'compact unpack leaves omitted framebuffer zero');

    const fullDirect = make();
    fullDirect[130] = 9;
    fullDirect[OFF_FB + 1] = 0x77;
    const fromFull = unpackStateBytes(fullDirect);
    eq(fromFull.length, STATE_SIZE, 'full unpack returns 22,560 B');
    eq(fromFull.wasCompact, false, 'full unpack reports wasCompact=false');
    check(Buffer.compare(Buffer.from(fromFull), Buffer.from(fullDirect)) === 0, 'full unpack preserves all 22,560 bytes');

    throwsLike(() => packCompactState(new Uint8Array(STATE_SIZE - 1)), /Invalid StateAcct length/, 'packCompactState rejects short input');
    throwsLike(() => unpackStateBytes(new Uint8Array(COMPACT_STATE_SIZE - 1)), /Invalid StateAcct length/, 'unpackStateBytes rejects < 8,192 B');
    throwsLike(() => parseStateAccount(new Uint8Array(COMPACT_STATE_SIZE - 1)), /Invalid StateAcct length/, 'parseStateAccount rejects < 8,192 B');

    const truncated = new Uint8Array(COMPACT_STATE_SIZE).fill(0xff);
    truncated[COMPACT_STATE_SIZE - 1] = 0x00;
    throwsLike(() => unpackStateBytes(truncated), /Truncated compact StateAcct RLE/, 'unpackStateBytes rejects truncated compact RLE');
    throwsLike(() => parseStateAccount(truncated), /Truncated compact StateAcct RLE/, 'parseStateAccount rejects truncated compact RLE');

    const overflow = new Uint8Array(COMPACT_STATE_SIZE);
    for (let i = 0; i < 200; i++) {
      overflow[128 + i * 2] = 0;
      overflow[128 + i * 2 + 1] = 0xff;
    }
    throwsLike(() => unpackStateBytes(overflow), /Compact StateAcct RLE overflow/, 'unpackStateBytes rejects overflow compact RLE');
    throwsLike(() => parseStateAccount(overflow), /Compact StateAcct RLE overflow/, 'parseStateAccount rejects overflow compact RLE');
  }

  const st = make();
  new DataView(st.buffer).setBigUint64(OFF_FRAME_COUNT, 42n, true);
  new DataView(st.buffer).setBigUint64(OFF_TOTAL_INSNS, 123456n, true);
  new DataView(st.buffer).setUint32(OFF_LAST_INSNS, 4321, true);
  st[OFF_LAST_HALT_FF] = 1;
  st[OFF_INITIALIZED] = 1;
  st.set(b58decode(TETRIS_ROM_PUBKEY), OFF_ROM_PUBKEY);
  const parsed = parseStateAccount(st);
  eq(parsed.frameCount, 42, 'parseStateAccount frameCount');
  eq(parsed.totalInsns, 123456, 'parseStateAccount totalInsns');
  eq(parsed.lastInsns, 4321, 'parseStateAccount lastInsns');
  eq(parsed.haltFf, 1, 'parseStateAccount haltFf');
  eq(parsed.initialized, 1, 'parseStateAccount initialized');
  eq(parsed.romPubkey, TETRIS_ROM_PUBKEY, 'parseStateAccount romPubkey');
  const zeroRom = make();
  eq(parseStateAccount(zeroRom).romPubkey, null, 'parseStateAccount zero ROM pubkey -> null');
});

// ===========================================================================
// 8b. Full 22,560 B StateAcct pool account (SLOT_BYTES=22560 compatibility)
// ===========================================================================
await section('8b. full 22,560 B StateAcct pool account', async () => {
  const F = freshEnv({ poolSize: 1, stateSize: STATE_SIZE });
  const tokenF = 'f'.repeat(64);
  const slot0 = slotPubkeyFor(0);
  F.mock.onStep = ({ state }) => writeTetrisState(state, {
    score: [0x42, 0x24, 0x01], lines: [0x12, 0x00], level: 0x03, hramC0: 0x37, ffe1: 0x00,
  });
  const boot = await call(bootPost, makeCtx(F.env, {
    method: 'POST', path: '/api/boot', token: tokenF, ip: IP_C, body: { cartId: 'tetris', displayName: 'full' },
  }));
  eq(boot.status, 200, 'full-account boot -> 200');
  const bootBytes = fromBase64(boot.json?.stateBase64 || '');
  eq(bootBytes.length, STATE_SIZE, 'full boot stateBase64 decodes to 22,560 bytes');
  eq(F.mock.accounts.get(slot0)?.data.length, STATE_SIZE, 'on-chain slot0 account is 22,560 B full');
  const bootParsed = parseStateAccount(bootBytes);
  eq(bootParsed.compact, false, 'full parseStateAccount compact=false');
  eq(bootParsed.frameCount, 7, 'full boot StateAcct frameCount=7');
  eq(bootParsed.romPubkey, TETRIS_ROM_PUBKEY, 'full boot StateAcct romPubkey');

  const step = await call(stepPost, makeCtx(F.env, {
    method: 'POST', path: '/api/step', token: tokenF, ip: IP_C,
    body: { slotPubkey: slot0, frames: [{ joypadMask: 0x80, maxInsns: 25000, renderPpu: 1 }] },
  }));
  eq(step.status, 200, 'full-account step -> 200');
  deepEq(step.json?.tetris, { score: 12442, lines: 12, level: 3, gameOver: false, freeRunJustEnded: false, runBestScore: 12442 }, 'full-account tetris metrics decoded from 22,560 B state');
  eq(step.json?.poolAvailable, 0, 'full-account step poolAvailable=0 (single slot leased)');
  const stepBytes = fromBase64(step.json?.stateBase64 || '');
  eq(stepBytes.length, STATE_SIZE, 'full step stateBase64 decodes to 22,560 bytes');
  eq(parseStateAccount(stepBytes).frameCount, 8, 'full step StateAcct frameCount=8');
});

// ===========================================================================
// 9. Config / misc edge cases (fresh env)
// ===========================================================================
await section('9. config + misc edge cases', async () => {
  const E = freshEnv({ poolSize: 1 });
  // Missing SPONSOR_SECRET_KEY but SPONSOR_PUBKEY set: read-only endpoints still work, tx endpoints 503.
  const envPubOnly = { ...E.env, SPONSOR_PUBKEY: sponsorKp.pubkey };
  delete envPubOnly.SPONSOR_SECRET_KEY;
  const st = await call(statusGet, makeCtx(envPubOnly, { path: '/api/status', token: TOKEN_A }));
  eq(st.status, 200, 'status with SPONSOR_PUBKEY fallback -> 200');
  eq(st.json?.sponsorPubkey, sponsorKp.pubkey, 'status fallback sponsorPubkey');
  const lb = await call(leaderboardGet, makeCtx(envPubOnly, { path: '/api/leaderboard' }));
  eq(lb.status, 200, 'leaderboard with SPONSOR_PUBKEY fallback -> 200');
  const bootNoKey = await call(bootPost, makeCtx(envPubOnly, {
    method: 'POST', path: '/api/boot', token: TOKEN_A, body: { cartId: 'tetris', displayName: 'tester' },
  }));
  eq(bootNoKey.status, 503, 'boot without SPONSOR_SECRET_KEY -> 503');
  eq(dbPlayer(E.sqlite, TOKEN_A).free_state, 0, 'failed config boot leaves free_state=0');
  eq(dbSlot(E.sqlite, 0).leased_by, null, 'failed config boot does not lease slot');

  const envNoKey = { ...E.env };
  delete envNoKey.SPONSOR_SECRET_KEY;
  const stNoKey = await call(statusGet, makeCtx(envNoKey, { path: '/api/status', token: TOKEN_A }));
  eq(stNoKey.status, 503, 'status without any sponsor config -> 503');

  // Hex SPONSOR_SECRET_KEY (128 hex chars) is accepted too.
  const hexEnv = { ...E.env, SPONSOR_SECRET_KEY: Array.from(concatBytes(SPONSOR_SEED, sponsorKp.pubBytes)).map((b) => b.toString(16).padStart(2, '0')).join('') };
  const stHex = await call(statusGet, makeCtx(hexEnv, { path: '/api/status', token: TOKEN_A }));
  eq(stHex.status, 200, 'hex SPONSOR_SECRET_KEY -> 200');
  eq(stHex.json?.sponsorPubkey, sponsorKp.pubkey, 'hex SPONSOR_SECRET_KEY derives same pubkey');

  // check-topup requires a registered wallet.
  const noWallet = await call(checkTopupPost, makeCtx(E.env, { method: 'POST', path: '/api/check-topup', token: TOKEN_A, body: {} }));
  eq(noWallet.status, 400, 'check-topup without registered wallet -> 400');

  // displayName: emoji truncation by code point, zero-width stripped.
  const regEmoji = await call(registerWalletPost, makeCtx(E.env, {
    method: 'POST', path: '/api/register-wallet', token: TOKEN_A,
    body: { senderWallet: senderA.pubkey, displayName: '😀'.repeat(20) },
  }));
  eq(Array.from(regEmoji.json?.player?.displayName || '').length, 16, 'displayName capped at 16 code points (no surrogate split)');
  const regZeroWidth = await call(registerWalletPost, makeCtx(E.env, {
    method: 'POST', path: '/api/register-wallet', token: TOKEN_A,
    body: { senderWallet: senderA.pubkey, displayName: 'he\u200Brmit' },
  }));
  eq(regZeroWidth.json?.player?.displayName, 'hermit', 'zero-width characters stripped from displayName');

  // A player may rebind to a different unregistered wallet; old wallet becomes claimable.
  const senderNew = await getSender('rebind');
  const rebind = await call(registerWalletPost, makeCtx(E.env, {
    method: 'POST', path: '/api/register-wallet', token: TOKEN_A,
    body: { senderWallet: senderNew.pubkey },
  }));
  eq(rebind.status, 200, 'rebind to another unregistered wallet -> 200');
  eq(rebind.json?.player?.senderWallet, senderNew.pubkey, 'rebind updates senderWallet');
  eq(rebind.json?.player?.displayName, 'hermit', 'rebind without displayName keeps existing name');
  const reclaim = await call(registerWalletPost, makeCtx(E.env, {
    method: 'POST', path: '/api/register-wallet', token: TOKEN_B,
    body: { senderWallet: senderA.pubkey },
  }));
  eq(reclaim.status, 200, 'old wallet claimable by another session after rebind');
  eq(reclaim.json?.player?.senderWallet, senderA.pubkey, 'old wallet bound to new session');
});

// ===========================================================================
// 10. Multi-RPC failover, v1 tx support, release beacon, paid Game Over, boot names
// ===========================================================================
await section('10. multi-RPC failover + v1 tx + release + paid Game Over', async () => {
  check(FREE_CLAIMED_IP_ERROR.includes('Compete…') && !FREE_CLAIMED_IP_ERROR.includes('Competes…'), 'FREE_CLAIMED_IP_ERROR uses Compete… shorthand');
  check(FREE_ATTEMPT_OVER_ERROR.includes('Compete…') && !FREE_ATTEMPT_OVER_ERROR.includes('Competes…'), 'FREE_ATTEMPT_OVER_ERROR uses Compete… shorthand');

  // 10a. SolanaRpc comma-separated URLs + failover rules.
  const rpcParsed = new SolanaRpc('https://rpc1.test, https://rpc2.test ,, https://rpc3.test');
  deepEq(rpcParsed.rpcUrls, ['https://rpc1.test', 'https://rpc2.test', 'https://rpc3.test'], 'SolanaRpc parses comma-separated RPC URLs');
  eq(rpcParsed.rpcUrl, 'https://rpc1.test', 'SolanaRpc.rpcUrl = first URL');
  const rpcDefault = new SolanaRpc('');
  deepEq(rpcDefault.rpcUrls, [DEFAULT_RPC_URL], 'SolanaRpc falls back to DEFAULT_RPC_URL');
  eq(rpcDefault.rpcUrl, DEFAULT_RPC_URL, 'SolanaRpc.rpcUrl default');

  const rpcFail = new SolanaRpc('https://a.test,https://b.test,https://c.test', { maxRetries: 0 });
  const calls429 = [];
  const bal = await withFetch(async (url, init) => {
    calls429.push(url);
    const body = JSON.parse(init.body);
    if (url === 'https://a.test') return new Response('rate limited', { status: 429 });
    if (url === 'https://b.test') return new Response('upstream down', { status: 503 });
    return jsonRpcResponse(body, { result: { value: 77 } });
  }, () => rpcFail.getBalance('pk'));
  eq(bal, 77, 'failover HTTP 429 + 503 -> third RPC result');
  deepEq(calls429, ['https://a.test', 'https://b.test', 'https://c.test'], 'failover tries RPC URLs in order');
  eq(rpcFail.lastWinningUrl, 'https://c.test', 'lastWinningUrl records the successful RPC');

  // After a failover win, subsequent calls try the winning URL first.
  const stickyCalls = [];
  const sticky = await withFetch(async (url, init) => {
    stickyCalls.push(url);
    const body = JSON.parse(init.body);
    return jsonRpcResponse(body, { result: 'sticky' });
  }, () => rpcFail.call('getSlot'));
  eq(sticky, 'sticky', 'sticky lastWinningUrl call success');
  deepEq(stickyCalls, ['https://c.test'], 'lastWinningUrl is tried first on subsequent calls');

  rpcFail.lastWinningUrl = null;
  const callsNet = [];
  const slotRes = await withFetch(async (url, init) => {
    callsNet.push(url);
    const body = JSON.parse(init.body);
    if (url === 'https://a.test') throw new TypeError('fetch failed');
    if (url === 'https://b.test') return jsonRpcResponse(body, { error: { code: -32005, message: 'Node is behind' } });
    return jsonRpcResponse(body, { result: 1234 });
  }, () => rpcFail.call('getSlot'));
  eq(slotRes, 1234, 'failover network error + -32005 -> third RPC result');
  deepEq(callsNet, ['https://a.test', 'https://b.test', 'https://c.test'], 'network/rate-limit failover order');

  rpcFail.lastWinningUrl = null;
  const callsMsg = [];
  const msgRes = await withFetch(async (url, init) => {
    callsMsg.push(url);
    const body = JSON.parse(init.body);
    if (url === 'https://a.test') return jsonRpcResponse(body, { error: { code: -32000, message: 'Too many requests, slow down' } });
    return jsonRpcResponse(body, { result: 'ok' });
  }, () => rpcFail.call('getSlot'));
  eq(msgRes, 'ok', 'failover on JSON-RPC "too many requests" message');
  deepEq(callsMsg, ['https://a.test', 'https://b.test'], 'message-rate-limit failover stops at first success');

  rpcFail.lastWinningUrl = null;

  const callsTimeout = [];
  const rpcTimeout = new SolanaRpc('https://a.test,https://b.test', { timeoutMs: 25, maxRetries: 0 });
  const timeoutRes = await withFetch((url, init) => {
    callsTimeout.push(url);
    if (url === 'https://a.test') {
      return new Promise((_, reject) => {
        init.signal.addEventListener('abort', () => reject(new Error('aborted')));
      });
    }
    const body = JSON.parse(init.body);
    return Promise.resolve(jsonRpcResponse(body, { result: 9 }));
  }, () => rpcTimeout.call('getSlot'));
  eq(timeoutRes, 9, 'failover on timeout/abort -> second RPC result');
  deepEq(callsTimeout, ['https://a.test', 'https://b.test'], 'timeout failover order');

  // Deterministic simulation failure (-32002) must NOT fail over to other endpoints.
  rpcFail.lastWinningUrl = null;
  const callsDet = [];
  let detErr = null;
  try {
    await withFetch(async (url, init) => {
      callsDet.push(url);
      const body = JSON.parse(init.body);
      return jsonRpcResponse(body, { error: { code: -32002, message: 'Transaction simulation failed: ProgramFailedToComplete' } });
    }, () => rpcFail.sendTransaction('AQ==', {}));
  } catch (err) {
    detErr = err;
  }
  eq(detErr?.rpcCode, -32002, '-32002 simulation failure surfaces immediately');
  deepEq(callsDet, ['https://a.test'], '-32002 does not fail over across RPCs');

  // Non-429/5xx HTTP error also does not fail over.
  rpcFail.lastWinningUrl = null;
  const calls400 = [];
  let httpErr = null;
  try {
    await withFetch(async (url, init) => {
      calls400.push(url);
      return new Response('bad request', { status: 400 });
    }, () => rpcFail.call('getSlot'));
  } catch (err) {
    httpErr = err;
  }
  eq(httpErr?.httpStatus, 400, 'HTTP 400 surfaces immediately');
  deepEq(calls400, ['https://a.test'], 'HTTP 400 does not fail over across RPCs');

  // All RPCs transient -> throws last HTTP error after cycling retries.
  const callsAll = [];
  let allErr = null;
  try {
    const rpcAll = new SolanaRpc('https://a.test,https://b.test', { maxRetries: 1 });
    await withFetch(async (url, init) => {
      callsAll.push(url);
      return new Response('down', { status: 500 });
    }, () => rpcAll.call('getSlot'));
  } catch (err) {
    allErr = err;
  }
  eq(allErr?.httpStatus, 500, 'all transient RPCs fail with last HTTP 500');
  deepEq(callsAll, ['https://a.test', 'https://b.test', 'https://a.test', 'https://b.test'], 'retry cycles across all URLs');

  // 10b. getTransaction defaults to maxSupportedTransactionVersion: 1, retries v0 on -32602.
  const rpcTx = new SolanaRpc('https://tx.test', { maxRetries: 0 });
  const txVersions = [];
  const txRes = await withFetch(async (url, init) => {
    const body = JSON.parse(init.body);
    txVersions.push(body.params[1].maxSupportedTransactionVersion);
    return jsonRpcResponse(body, { result: { slot: 55 } });
  }, () => rpcTx.getTransaction('sig1'));
  eq(txRes?.slot, 55, 'getTransaction returns RPC result');
  deepEq(txVersions, [1], 'getTransaction sends maxSupportedTransactionVersion: 1');

  const fallbackVersions = [];
  const fbRes = await withFetch(async (url, init) => {
    const body = JSON.parse(init.body);
    fallbackVersions.push(body.params[1].maxSupportedTransactionVersion);
    if (body.params[1].maxSupportedTransactionVersion === 1) {
      return jsonRpcResponse(body, { error: { code: -32602, message: 'Invalid params' } });
    }
    return jsonRpcResponse(body, { result: { slot: 56 } });
  }, () => rpcTx.getTransaction('sig2'));
  eq(fbRes?.slot, 56, 'getTransaction -32602 falls back to v0');
  deepEq(fallbackVersions, [1, 0], 'getTransaction retries once with maxSupportedTransactionVersion: 0');

  // Integration: check-topup reads v1 txs, and falls back to v0 when the RPC rejects v1.
  const E = freshEnv({ poolSize: 5 });
  const token10 = 'r'.repeat(64);
  const reg10 = await call(registerWalletPost, makeCtx(E.env, {
    method: 'POST', path: '/api/register-wallet', token: token10, ip: IP_A,
    body: { senderWallet: senderA.pubkey, displayName: 'ten' },
  }));
  eq(reg10.status, 200, '10 player register wallet -> 200');
  const now10 = Math.floor(Date.now() / 1000);
  const depV1 = await E.mock.addDeposit(senderA, 10_000, { blockTime: now10, label: 'dep-v1' });
  const topV1 = await call(checkTopupPost, makeCtx(E.env, { method: 'POST', path: '/api/check-topup', token: token10, body: {} }));
  eq(topV1.status, 200, 'check-topup v1 -> 200');
  deepEq(topV1.json?.matchedSigs, [depV1.signature], 'check-topup matches deposit fetching v1');
  check(E.mock.txVersionSeen.length > 0 && E.mock.txVersionSeen.every((v) => v === 1), 'check-topup sends maxSupportedTransactionVersion: 1');
  eq(topV1.json?.player?.txCredits, 2, 'check-topup credits 2 txs');

  E.mock.rejectTxVersion1 = true;
  E.mock.txVersionSeen = [];
  const depV0 = await E.mock.addDeposit(senderA, 5000, { blockTime: now10, label: 'dep-v0' });
  const topV0 = await call(checkTopupPost, makeCtx(E.env, { method: 'POST', path: '/api/check-topup', token: token10, body: {} }));
  eq(topV0.status, 200, 'check-topup -32602 fallback -> 200');
  deepEq(topV0.json?.matchedSigs, [depV0.signature], 'check-topup matches deposit after v0 fallback');
  deepEq(E.mock.txVersionSeen, [1, 0], 'check-topup retries getTransaction with v0 on -32602');
  E.mock.rejectTxVersion1 = false;

  // 10c. Integration: boot with comma-separated RPCs fails over 429 + network error to the live RPC.
  const ER = freshEnv({ poolSize: 5 });
  ER.env.SOLANA_RPC_URL = 'https://down1.rpc.local,https://down2.rpc.local,https://mock.rpc.local';
  const tokenR = 'u'.repeat(64);
  let downHits = 0;
  const bootFailover = await withFetch(async (url, init) => {
    if (url === 'https://down1.rpc.local') { downHits++; return new Response('rate limited', { status: 429 }); }
    if (url === 'https://down2.rpc.local') { downHits++; throw new Error('ECONNRESET'); }
    return mockFetch(url, init);
  }, () => call(bootPost, makeCtx(ER.env, {
    method: 'POST', path: '/api/boot', token: tokenR, ip: IP_A, body: { displayName: 'failover' },
  })));
  eq(bootFailover.status, 200, 'boot succeeds via multi-RPC failover -> 200');
  check(downHits >= 2, 'boot failed over past both dead RPCs');
  eq(bootFailover.json?.slotPubkey, slotPubkeyFor(0), 'failover boot claims slot0');
  check(typeof bootFailover.json?.signature === 'string' && b58decode(bootFailover.json.signature).length === 64, 'failover boot signature valid');

  // 10d. POST /api/release: Bearer, sendBeacon JSON playerToken, auth precedence, idempotency.
  const relBearer = await call(releasePost, makeCtx(ER.env, {
    method: 'POST', path: '/api/release', token: tokenR, ip: IP_A, body: {},
  }));
  eq(relBearer.status, 200, 'release via Bearer -> 200');
  eq(relBearer.json?.ok, true, 'release Bearer ok');
  eq(relBearer.json?.released, true, 'release Bearer released=true');
  eq(relBearer.json?.poolAvailable, 5, 'release Bearer poolAvailable=5');
  eq(relBearer.json?.player?.activeSlotPubkey, null, 'release Bearer player.activeSlotPubkey=null');
  check(!JSON.stringify(relBearer.json).includes('Competes…') && !JSON.stringify(relBearer.json).includes('Competes...'), 'release response has no Competes shorthand');

  const bootBeacon = await withFetch(async (url, init) => {
    if (url === 'https://down1.rpc.local') return new Response('rate limited', { status: 429 });
    if (url === 'https://down2.rpc.local') throw new Error('ECONNRESET');
    return mockFetch(url, init);
  }, () => call(bootPost, makeCtx(ER.env, {
    method: 'POST', path: '/api/boot', token: 's'.repeat(64), ip: IP_B, body: { displayName: 'beacon' },
  })));
  eq(bootBeacon.status, 200, 'beacon player boot -> 200');
  const relBeacon = await call(releasePost, makeCtx(ER.env, {
    method: 'POST', path: '/api/release', token: null, ip: IP_B, body: { playerToken: 's'.repeat(64) },
  }));
  eq(relBeacon.status, 200, 'release via body playerToken (sendBeacon style) -> 200');
  eq(relBeacon.json?.released, true, 'sendBeacon release released=true');
  eq(relBeacon.json?.poolAvailable, 5, 'sendBeacon release poolAvailable=5');
  eq(relBeacon.json?.player?.activeSlotPubkey, null, 'sendBeacon release clears active slot');
  eq(relBeacon.json?.player?.displayName, 'beacon', 'sendBeacon release returns player view');

  const relNoLease = await call(releasePost, makeCtx(ER.env, {
    method: 'POST', path: '/api/release', token: 's'.repeat(64), ip: IP_B, body: {},
  }));
  eq(relNoLease.status, 200, 'release without lease -> 200');
  eq(relNoLease.json?.released, false, 'release without lease released=false');

  const relBadBody = await call(releasePost, makeCtx(ER.env, {
    method: 'POST', path: '/api/release', token: null, ip: IP_B, body: { playerToken: 'too-short' },
  }));
  eq(relBadBody.status, 401, 'release with invalid body playerToken -> 401');
  const relNoToken = await call(releasePost, makeCtx(ER.env, {
    method: 'POST', path: '/api/release', token: null, ip: IP_B, body: {},
  }));
  eq(relNoToken.status, 401, 'release without any token -> 401');
  const relHeaderWins = await call(releasePost, makeCtx(ER.env, {
    method: 'POST', path: '/api/release', token: 'short', ip: IP_B, body: { playerToken: tokenR },
  }));
  eq(relHeaderWins.status, 401, 'invalid Authorization header rejects even with valid body playerToken');

  // 10e. Boot displayName update rules on a new token.
  const tokenName = 't'.repeat(64);
  const liveFetch = async (url, init) => {
    if (url === 'https://down1.rpc.local') return new Response('rate limited', { status: 429 });
    if (url === 'https://down2.rpc.local') throw new Error('ECONNRESET');
    return mockFetch(url, init);
  };
  const nameBoot = await withFetch(liveFetch, () => call(bootPost, makeCtx(ER.env, {
    method: 'POST', path: '/api/boot', token: tokenName, ip: IP_C, body: { displayName: '  Alpha  ' },
  })));
  eq(nameBoot.status, 200, 'boot with displayName Alpha -> 200');
  eq(nameBoot.json?.player?.displayName, 'Alpha', 'boot sanitizes displayName -> Alpha');
  eq(dbPlayer(ER.sqlite, tokenName)?.display_name, 'Alpha', 'db display_name=Alpha');

  const nameUpdate = await withFetch(liveFetch, () => call(bootPost, makeCtx(ER.env, {
    method: 'POST', path: '/api/boot', token: tokenName, ip: IP_C, body: { displayName: '  Beta\u0000  ' },
  })));
  eq(nameUpdate.status, 200, 'boot with updated displayName -> 200');
  eq(nameUpdate.json?.player?.displayName, 'Beta', 'boot sanitizes and updates displayName -> Beta');
  eq(nameUpdate.json?.player?.freeTxsLeft, 358, 'name update boot consumes 1 free tx -> 358');

  const nameBlank = await withFetch(liveFetch, () => call(bootPost, makeCtx(ER.env, {
    method: 'POST', path: '/api/boot', token: tokenName, ip: IP_C, body: { displayName: '\u0000\u0007' },
  })));
  eq(nameBlank.status, 200, 'boot with blank displayName keeps existing player name');
  eq(nameBlank.json?.player?.displayName, 'Beta', 'blank boot displayName preserves Beta');

  // 10f. Paid Game Over releases cabinet immediately + runBestScore covers zeroed BCD score.
  const EP = freshEnv({ poolSize: 5 });
  const tokenP = 'p'.repeat(64);
  const regP = await call(registerWalletPost, makeCtx(EP.env, {
    method: 'POST', path: '/api/register-wallet', token: tokenP, ip: IP_A,
    body: { senderWallet: senderA.pubkey, displayName: 'paid' },
  }));
  eq(regP.status, 200, 'paid player register -> 200');
  const nowP = Math.floor(Date.now() / 1000);
  await EP.mock.addDeposit(senderA, 50_000, { blockTime: nowP, label: 'paid-dep' });
  const topP = await call(checkTopupPost, makeCtx(EP.env, { method: 'POST', path: '/api/check-topup', token: tokenP, body: {} }));
  eq(topP.json?.player?.txCredits, 10, 'paid player has 10 credits');

  let pFrame = null;
  EP.mock.onStep = ({ state }) => { if (pFrame) pFrame(state); };
  const bootP = await call(bootPost, makeCtx(EP.env, {
    method: 'POST', path: '/api/boot', token: tokenP, ip: IP_A, body: { cartId: 'tetris' },
  }));
  eq(bootP.status, 200, 'paid player boot -> 200');
  eq(bootP.json?.poolAvailable, 4, 'paid player boot poolAvailable=4');
  const slotP = bootP.json?.slotPubkey;
  eq(slotP, slotPubkeyFor(0), 'paid player claims slot0');
  eq(bootP.json?.player?.txCredits, 9, 'paid boot consumes 1 credit -> 9');

  pFrame = (s) => writeTetrisState(s, { score: [0x00, 0x00, 0x03], lines: [0x40, 0x00], level: 0x04, hramC0: 0x37, ffe1: 0x00 });
  const playP = await call(stepPost, makeCtx(EP.env, {
    method: 'POST', path: '/api/step', token: tokenP, ip: IP_A,
    body: { slotPubkey: slotP, frames: [{ joypadMask: 0x80, maxInsns: 25000, renderPpu: 1 }] },
  }));
  eq(playP.status, 200, 'paid gameplay step -> 200');
  deepEq(playP.json?.tetris, { score: 30000, lines: 40, level: 4, gameOver: false, freeRunJustEnded: false, runBestScore: 30000 }, 'paid gameplay tetris 30,000/40/4');
  eq(playP.json?.player?.bestScore, 30000, 'paid gameplay sets bestScore=30,000');

  // Game Over frame with BCD score already cleared to zero: runBestScore still counts.
  pFrame = (s) => writeTetrisState(s, { score: [0x00, 0x00, 0x00], lines: [0x00, 0x00], level: 0x00, hramC0: 0x37, ffe1: 0x04 });
  const overP = await call(stepPost, makeCtx(EP.env, {
    method: 'POST', path: '/api/step', token: tokenP, ip: IP_A,
    body: { slotPubkey: slotP, frames: [{ joypadMask: 0, maxInsns: 25000, renderPpu: 1 }] },
  }));
  eq(overP.status, 200, 'paid Game Over step -> 200');
  deepEq(overP.json?.tetris, { score: 0, lines: 0, level: 0, gameOver: true, freeRunJustEnded: false, runBestScore: 30000 }, 'paid Game Over with zeroed BCD keeps runBestScore=30,000');
  eq(overP.json?.player?.bestScore, 30000, 'paid Game Over keeps bestScore=30,000');
  eq(overP.json?.player?.bestLines, 40, 'paid Game Over keeps bestLines=40');
  eq(overP.json?.player?.bestLevel, 4, 'paid Game Over keeps bestLevel=4');
  eq(overP.json?.player?.bestTxSig, playP.json?.signature, 'paid Game Over keeps gameplay bestTxSig');
  eq(overP.json?.poolAvailable, 5, 'paid Game Over returns cabinet to pool immediately');
  eq(overP.json?.player?.activeSlotPubkey, null, 'paid Game Over clears activeSlotPubkey');
  const paidReleasedSlot = dbSlot(EP.sqlite, 0);
  eq(paidReleasedSlot.leased_by, null, 'paid Game Over releases slot0');
  eq(paidReleasedSlot.cart_id, null, 'paid Game Over clears slot0 cart_id');
  eq(paidReleasedSlot.lease_expires_at, 0, 'paid Game Over sets lease_expires_at=0');
  eq(paidReleasedSlot.in_game_seen, 0, 'paid Game Over resets in_game_seen');
  eq(paidReleasedSlot.run_best_score, 0, 'paid Game Over resets run_best_score');
  eq(paidReleasedSlot.run_best_lines, 0, 'paid Game Over resets run_best_lines');
  eq(paidReleasedSlot.run_best_level, 0, 'paid Game Over resets run_best_level');
  eq(paidReleasedSlot.last_tx_sig, overP.json?.signature, 'paid Game Over records final tx sig on released slot');
  eq(overP.json?.player?.txCredits, 7, 'paid run consumed 3 credits -> 7');

  // Game Over frame carrying the only score of the run: players.best_score updated from finalRunScore.
  const tokenP2 = 'q'.repeat(64);
  const regP2 = await call(registerWalletPost, makeCtx(EP.env, {
    method: 'POST', path: '/api/register-wallet', token: tokenP2, ip: IP_B,
    body: { senderWallet: senderB.pubkey, displayName: 'paid2' },
  }));
  eq(regP2.status, 200, 'second paid player register -> 200');
  await EP.mock.addDeposit(senderB, 15_000, { blockTime: nowP, label: 'paid2-dep' });
  const topP2 = await call(checkTopupPost, makeCtx(EP.env, { method: 'POST', path: '/api/check-topup', token: tokenP2, body: {} }));
  eq(topP2.json?.player?.txCredits, 3, 'second paid player has 3 credits');
  const bootP2 = await call(bootPost, makeCtx(EP.env, {
    method: 'POST', path: '/api/boot', token: tokenP2, ip: IP_B, body: { cartId: 'tetris' },
  }));
  eq(bootP2.status, 200, 'second paid player boot -> 200');
  const slotP2 = bootP2.json?.slotPubkey;
  eq(slotP2, slotPubkeyFor(0), 'second paid player reuses freed slot0');

  pFrame = (s) => writeTetrisState(s, { score: [0x00, 0x00, 0x00], lines: [0x00, 0x00], level: 0x00, hramC0: 0x37, ffe1: 0x00 });
  const playP2 = await call(stepPost, makeCtx(EP.env, {
    method: 'POST', path: '/api/step', token: tokenP2, ip: IP_B,
    body: { slotPubkey: slotP2, frames: [{ joypadMask: 0x80, maxInsns: 25000, renderPpu: 1 }] },
  }));
  eq(playP2.status, 200, 'second paid player gameplay step -> 200');
  eq(playP2.json?.player?.bestScore, 0, 'zero-score gameplay leaves bestScore=0');
  eq(dbSlot(EP.sqlite, 0).in_game_seen, 1, 'zero-score gameplay marks in_game_seen=1');

  pFrame = (s) => writeTetrisState(s, { score: [0x00, 0x10, 0x00], lines: [0x07, 0x00], level: 0x01, hramC0: 0x37, ffe1: 0x04 });
  const overP2 = await call(stepPost, makeCtx(EP.env, {
    method: 'POST', path: '/api/step', token: tokenP2, ip: IP_B,
    body: { slotPubkey: slotP2, frames: [{ joypadMask: 0, maxInsns: 25000, renderPpu: 1 }] },
  }));
  eq(overP2.status, 200, 'second paid Game Over carrying score -> 200');
  deepEq(overP2.json?.tetris, { score: 1000, lines: 7, level: 1, gameOver: true, freeRunJustEnded: false, runBestScore: 1000 }, 'Game Over frame score counts as runBestScore');
  eq(overP2.json?.player?.bestScore, 1000, 'players.best_score updated from finalRunScore');
  eq(overP2.json?.player?.bestLines, 7, 'players.best_lines from Game Over frame');
  eq(overP2.json?.player?.bestLevel, 1, 'players.best_level from Game Over frame');
  eq(overP2.json?.player?.bestTxSig, overP2.json?.signature, 'bestTxSig = Game Over signature');
  eq(overP2.json?.poolAvailable, 5, 'second paid Game Over returns cabinet to pool');
  eq(dbSlot(EP.sqlite, 0).leased_by, null, 'second paid Game Over releases slot0');
});

// ===========================================================================
// 11. Fast-forward boot: 1 charge for 7 frames, graceful Tx #2 fallback
// ===========================================================================
await section('11. fast-forward boot charge + fallback', async () => {
  // 11a. Free boot: 2 txs advance 7 frames and burn exactly 1 free move.
  const A = freshEnv({ poolSize: 2 });
  A.mock.onStep = () => {};
  const tokenFree = 'g'.repeat(64);
  const freeBoot = await call(bootPost, makeCtx(A.env, {
    method: 'POST', path: '/api/boot', token: tokenFree, ip: IP_A, body: { displayName: 'freefast' },
  }));
  eq(freeBoot.status, 200, '11a free fast-forward boot -> 200');
  eq(freeBoot.json?.bootSignatures?.length, 2, '11a free boot returns 2 bootSignatures');
  eq(A.mock.sentTxs.length, 2, '11a free boot sends exactly 2 txs');
  eq(A.mock.sentTxs[0].instructions.length, 4, '11a Tx #1 = CU + Init + 2 StepFrames');
  eq(A.mock.sentTxs[1].instructions.length, 6, '11a Tx #2 = CU + 5 StepFrames');
  eq(readU32LE(A.mock.sentTxs[0].instructions[0].data, 1), 1_400_000, '11a Tx #1 cuLimit = 1,400,000');
  eq(readU32LE(A.mock.sentTxs[1].instructions[0].data, 1), 1_400_000, '11a Tx #2 cuLimit = 1,400,000');
  deepEq(freeBoot.json?.bootSignatures, [A.mock.sentTxs[0].signature, A.mock.sentTxs[1].signature], '11a bootSignatures = [sig1, sig2]');
  eq(freeBoot.json?.signature, A.mock.sentTxs[1].signature, '11a response signature = Tx #2');
  eq(parseStateAccount(fromBase64(freeBoot.json?.stateBase64 || '')).frameCount, 7, '11a free boot advances 7 frames');
  eq(freeBoot.json?.player?.freeTxsLeft, 359, '11a freeTxsLeft=359 (only 1 free tx burned)');
  const freeRow = dbPlayer(A.sqlite, tokenFree);
  eq(freeRow.free_state, 1, '11a freeState=1');
  eq(freeRow.free_txs_used, 1, '11a 7 frames cost exactly 1 free tx');
  eq(freeRow.tx_credits, 0, '11a free boot consumes no paid credits');
  eq(dbSlot(A.sqlite, 0).leased_by, sha256Hex(tokenFree), '11a slot stays leased');
  eq(dbSlot(A.sqlite, 0).last_tx_sig, A.mock.sentTxs[1].signature, '11a last_tx_sig = final boot signature');

  // 11a-paid. Paid boot: 7 frames across 2 txs costs exactly 1 credit.
  const releaseFree = await call(releasePost, makeCtx(A.env, {
    method: 'POST', path: '/api/release', token: tokenFree, ip: IP_A, body: {},
  }));
  eq(releaseFree.status, 200, '11a release free slot -> 200');
  const tokenPaid = 'h'.repeat(64);
  const regPaid = await call(registerWalletPost, makeCtx(A.env, {
    method: 'POST', path: '/api/register-wallet', token: tokenPaid, ip: IP_B,
    body: { senderWallet: senderA.pubkey, displayName: 'paidfast' },
  }));
  eq(regPaid.status, 200, '11a paid player register -> 200');
  await A.mock.addDeposit(senderA, 15_000, { blockTime: Math.floor(Date.now() / 1000), label: 'fast-paid' });
  const topPaid = await call(checkTopupPost, makeCtx(A.env, { method: 'POST', path: '/api/check-topup', token: tokenPaid, body: {} }));
  eq(topPaid.json?.player?.txCredits, 3, '11a paid player has 3 credits');
  const sentBeforePaid = A.mock.sentTxs.length;
  const paidBoot = await call(bootPost, makeCtx(A.env, {
    method: 'POST', path: '/api/boot', token: tokenPaid, ip: IP_B, body: { cartId: 'tetris' },
  }));
  eq(paidBoot.status, 200, '11a paid fast-forward boot -> 200');
  eq(paidBoot.json?.bootSignatures?.length, 2, '11a paid boot returns 2 bootSignatures');
  eq(A.mock.sentTxs.length - sentBeforePaid, 2, '11a paid boot sends exactly 2 txs');
  eq(paidBoot.json?.player?.txCredits, 2, '11a paid boot charges exactly 1 credit for 7 frames');
  eq(parseStateAccount(fromBase64(paidBoot.json?.stateBase64 || '')).frameCount, 7, '11a paid boot frameCount=7');
  eq(dbSlot(A.sqlite, 0).leased_by, sha256Hex(tokenPaid), '11a paid boot leases slot0');

  // 11b. Paid Tx #2 failure: graceful fallback keeps 1 credit charged and slot leased.
  const paidAttemptBase = A.mock.sendAttempts;
  const paidSentBeforeFb = A.mock.sentTxs.length;
  A.mock.onSend = ({ attempt }) => {
    if (attempt === paidAttemptBase + 2) {
      A.mock.failNextSend = { code: -32002, message: 'Transaction simulation failed: Error processing Instruction 1' };
    }
  };
  const paidFb = await call(bootPost, makeCtx(A.env, {
    method: 'POST', path: '/api/boot', token: tokenPaid, ip: IP_B, body: { cartId: 'tetris' },
  }));
  A.mock.onSend = null;
  eq(paidFb.status, 200, '11b paid Tx #2 failure still returns 200');
  eq(paidFb.json?.ok, true, '11b paid fallback ok=true');
  eq(paidFb.json?.bootSignatures?.length, 1, '11b paid fallback bootSignatures=[sig1]');
  eq(A.mock.sentTxs.length - paidSentBeforeFb, 1, '11b paid fallback lands only Tx #1');
  deepEq(paidFb.json?.bootSignatures, [A.mock.sentTxs[paidSentBeforeFb].signature], '11b paid fallback exactly [sig1]');
  eq(paidFb.json?.signature, A.mock.sentTxs[paidSentBeforeFb].signature, '11b paid fallback signature = Tx #1');
  eq(paidFb.json?.player?.txCredits, 1, '11b paid fallback keeps 1 credit charged (not 2)');
  eq(parseStateAccount(fromBase64(paidFb.json?.stateBase64 || '')).frameCount, 2, '11b paid fallback frameCount=2');
  eq(dbSlot(A.sqlite, 0).leased_by, sha256Hex(tokenPaid), '11b paid fallback keeps slot leased');
  eq(dbSlot(A.sqlite, 0).last_tx_sig, A.mock.sentTxs[paidSentBeforeFb].signature, '11b paid fallback last_tx_sig = sig1');

  // 11b-free. Free Tx #2 failure: 200 OK, bootSignatures=[sig1], frameCount=2, 1 free tx kept, slot leased.
  const B = freshEnv({ poolSize: 2 });
  B.mock.onStep = () => {};
  const tokenFb = 'i'.repeat(64);
  let armedOnAttempt = null;
  B.mock.onSend = ({ attempt }) => {
    if (attempt === 2) {
      armedOnAttempt = attempt;
      B.mock.failNextSend = { code: -32002, message: 'Transaction simulation failed: Error processing Instruction 1' };
    }
  };
  const fb = await call(bootPost, makeCtx(B.env, {
    method: 'POST', path: '/api/boot', token: tokenFb, ip: IP_A, body: { displayName: 'fallback' },
  }));
  eq(armedOnAttempt, 2, '11b-free Tx #2 failure armed after Tx #1 succeeded');
  eq(fb.status, 200, '11b-free Tx #2 failure still returns 200');
  eq(fb.json?.ok, true, '11b-free fallback ok=true');
  eq(fb.json?.bootSignatures?.length, 1, '11b-free fallback bootSignatures=[sig1]');
  deepEq(fb.json?.bootSignatures, [B.mock.sentTxs[0].signature], '11b-free fallback exactly [sig1]');
  eq(fb.json?.signature, B.mock.sentTxs[0].signature, '11b-free fallback signature = Tx #1');
  eq(B.mock.sentTxs.length, 1, '11b-free only Tx #1 landed');
  eq(B.mock.sendAttempts, 2, '11b-free Tx #2 attempted once');
  eq(parseStateAccount(fromBase64(fb.json?.stateBase64 || '')).frameCount, 2, '11b-free fallback frameCount=2');
  const fbRow = dbPlayer(B.sqlite, tokenFb);
  eq(fbRow.free_state, 1, '11b-free fallback keeps freeState=1');
  eq(fbRow.free_txs_used, 1, '11b-free fallback keeps the single 1 free charge');
  eq(dbSlot(B.sqlite, 0).leased_by, sha256Hex(tokenFb), '11b-free fallback keeps slot leased');
  eq(dbSlot(B.sqlite, 0).last_tx_sig, B.mock.sentTxs[0].signature, '11b-free fallback last_tx_sig = sig1');

  // 11c. fastForward:false skips Tx #2 and boots only 2 frames.
  const C = freshEnv({ poolSize: 1 });
  C.mock.onStep = () => {};
  const tokenNoFf = 'j'.repeat(64);
  const noFf = await call(bootPost, makeCtx(C.env, {
    method: 'POST', path: '/api/boot', token: tokenNoFf, ip: IP_A, body: { displayName: 'nofast', fastForward: false },
  }));
  eq(noFf.status, 200, '11c fastForward:false boot -> 200');
  eq(noFf.json?.bootSignatures?.length, 1, '11c fastForward:false returns 1 bootSignatures');
  eq(C.mock.sentTxs.length, 1, '11c fastForward:false sends only Tx #1');
  eq(parseStateAccount(fromBase64(noFf.json?.stateBase64 || '')).frameCount, 2, '11c fastForward:false frameCount=2');
  eq(dbPlayer(C.sqlite, tokenNoFf).free_txs_used, 1, '11c fastForward:false still charges 1 free tx');

  // 11d. Tx #1 failure: 502, refunds the 1 charge, releases the slot, never attempts Tx #2.
  const D = freshEnv({ poolSize: 1 });
  D.mock.onStep = () => {};
  const tokenT1 = 'k'.repeat(64);
  D.mock.failNextSend = { code: -32002, message: 'Transaction simulation failed: Error processing Instruction 1' };
  const fail1 = await call(bootPost, makeCtx(D.env, {
    method: 'POST', path: '/api/boot', token: tokenT1, ip: IP_A, body: { displayName: 'failtx1' },
  }));
  eq(fail1.status, 502, '11d Tx #1 failure -> 502');
  eq(fail1.json?.ok, false, '11d Tx #1 failure ok=false');
  eq(fail1.json?.error, 'Solana transaction failed; your game allowance was not charged.', '11d human-legible refund message');
  eq(fail1.json?.bootSignatures, undefined, '11d failed boot returns no bootSignatures');
  eq(D.mock.sentTxs.length, 0, '11d no boot tx landed');
  eq(D.mock.sendAttempts, 1, '11d Tx #2 never attempted after Tx #1 failure');
  const failRow = dbPlayer(D.sqlite, tokenT1);
  eq(failRow.free_state, 1, '11d freeState stays 1 after refund');
  eq(failRow.free_txs_used, 0, '11d Tx #1 failure refunds the 1 free charge');
  eq(dbSlot(D.sqlite, 0).leased_by, null, '11d Tx #1 failure releases slot');
});

// ===========================================================================
// 12. Human-legible copy + zero banned copy anywhere in functions/
// ===========================================================================
await section('12. human-legible copy hygiene', async () => {
  eq(FREE_CLAIMED_IP_ERROR, 'Free game already used on this connection. Add SOL to Compete… to keep playing.', 'FREE_CLAIMED_IP_ERROR exact human copy');
  eq(FREE_ATTEMPT_OVER_ERROR, 'Free game complete! Save your sending wallet and add SOL to Compete… to keep playing.', 'FREE_ATTEMPT_OVER_ERROR exact human copy');
  eq(POOL_BUSY_ERROR, 'All 5 arcade cabinets are currently in active games. Try again in a moment.', 'POOL_BUSY_ERROR exact human copy');
  eq(NAME_REQUIRED_ERROR, 'Enter your name (1–16 characters) for the leaderboard before starting.', 'NAME_REQUIRED_ERROR exact human copy');
  check(!FREE_CLAIMED_IP_ERROR.includes('Competes…') && !FREE_ATTEMPT_OVER_ERROR.includes('Competes…'), 'Compete… shorthand preserved (never Competes…)');

  const functionsDir = path.resolve(HERE, '../functions');
  const files = [];
  const walk = (dir) => {
    for (const ent of readdirSync(dir, { withFileTypes: true })) {
      const full = path.join(dir, ent.name);
      if (ent.isDirectory()) walk(full);
      else files.push(full);
    }
  };
  walk(functionsDir);
  check(files.length > 0, 'functions/ contains files to scan');
  const banned = ['play forever', 'tx credits', '2,000 txs'];
  for (const file of files) {
    const text = readFileSync(file, 'utf8').toLowerCase();
    for (const phrase of banned) {
      check(!text.includes(phrase), `${path.relative(functionsDir, file)} has no "${phrase}"`);
    }
  }
});

// ===========================================================================
// 13. Multi-batch /api/step (body.batches) + Jito atomic bundle fast-path
// ===========================================================================
await section('13. multi-batch step + Jito bundle', async () => {
  // JITO_BUNDLE_URL config parsing.
  const jitoCfg = resolveConfig({ JITO_BUNDLE_URL: ' https://j1.test , https://j2.test ,, ' });
  deepEq(jitoCfg.jitoBundleUrls, ['https://j1.test', 'https://j2.test'], 'resolveConfig parses comma-separated JITO_BUNDLE_URL');
  deepEq(resolveConfig({}).jitoBundleUrls, [], 'resolveConfig jitoBundleUrls=[] when unset');

  const mkFrames = (n, maxInsns = 17000) => Array.from({ length: n }, () => ({ joypadMask: 0, maxInsns, renderPpu: 0 }));
  const MB = freshEnv({ poolSize: 2 });
  MB.env.SOLANA_RPC_URL = 'https://mock-multibatch.rpc.local';
  MB.mock.onStep = () => {};
  const tokenMB = 'm'.repeat(64);
  const mbSlot = slotPubkeyFor(0);
  const mbBoot = await call(bootPost, makeCtx(MB.env, {
    method: 'POST', path: '/api/boot', token: tokenMB, ip: IP_A, body: { displayName: 'multi' },
  }));
  eq(mbBoot.status, 200, '13 boot for multi-batch -> 200');
  eq(mbBoot.json?.slotPubkey, mbSlot, '13 boot claims slot0');
  const frameAfterBootMB = parseStateAccount(fromBase64(mbBoot.json?.stateBase64 || '')).frameCount;

  // 13a. 3 sub-batches x 7 frames = 21 frames: 3 credits, 3 sequential txs with unique CU nonces.
  MB.mock.blockhashCalls = 0;
  const sentBeforeMB = MB.mock.sentTxs.length;
  const mb1 = await call(stepPost, makeCtx(MB.env, {
    method: 'POST', path: '/api/step', token: tokenMB, ip: IP_A,
    body: { slotPubkey: mbSlot, batches: [mkFrames(7), mkFrames(7), mkFrames(7)] },
  }));
  eq(mb1.status, 200, '13a 3-sub-batch step -> 200');
  eq(mb1.json?.ok, true, '13a ok=true');
  eq(mb1.json?.signatures?.length, 3, '13a signatures.length=3');
  eq(mb1.json?.framesCommitted, 21, '13a framesCommitted=21');
  eq(mb1.json?.signature, mb1.json?.signatures?.[2], '13a signature = signatures[2]');
  eq(mb1.json?.player?.freeTxsLeft, 356, '13a 3 sub-batches charge 3 free txs -> 356 left');
  eq(dbPlayer(MB.sqlite, tokenMB).free_txs_used, 4, '13a db free_txs_used = boot 1 + 3 batches');
  eq(parseStateAccount(fromBase64(mb1.json?.stateBase64 || '')).frameCount, frameAfterBootMB + 21, '13a state advanced 21 frames');
  const mbTxs = MB.mock.sentTxs.slice(sentBeforeMB);
  eq(mbTxs.length, 3, '13a sends exactly 3 sequential txs');
  deepEq(mb1.json?.signatures, mbTxs.map((t) => t.signature), '13a signatures match sent txs');
  eq(MB.mock.blockhashCalls, 1, '13a blockhash fetched once and cached across 3 sequential txs');
  deepEq(mbTxs.map((t) => t.recentBlockhash), [BLOCKHASH, BLOCKHASH, BLOCKHASH], '13a all 3 txs share cached blockhash');
  const mbCuLimits = mbTxs.map((t) => readU32LE(t.instructions[0].data, 1));
  eq(new Set(mbCuLimits).size, 3, '13a 3 txs carry 3 distinct CU limit nonces');
  for (const [i, limit] of mbCuLimits.entries()) {
    check(limit <= 1_400_000 - 1 && limit >= 1_400_000 - 32768, `13a tx ${i} unique cuLimit=${limit} in nonce range`);
    eq(mbTxs[i].instructions.length, 8, `13a tx ${i} = CU + 7 StepFrames`);
  }
  const mbSendOpts = MB.mock.sendCalls.slice(-3).map((c) => c.opts);
  check(mbSendOpts.every((o) => o.skipPreflight === true && o.preflightCommitment === 'processed'), '13a multi-batch uses skipPreflight + processed preflightCommitment');

  // 13b. Partial-allowance clamp: 2 credits left, 4 sub-batches sent -> executes only first 2.
  MB.sqlite.prepare('UPDATE players SET tx_credits = 2, free_state = 2, free_txs_used = 0 WHERE token_hash = ?').run(sha256Hex(tokenMB));
  const sentBeforeClamp = MB.mock.sentTxs.length;
  const frameBeforeClamp = parseStateAccount(fromBase64(mb1.json?.stateBase64 || '')).frameCount;
  const mb2 = await call(stepPost, makeCtx(MB.env, {
    method: 'POST', path: '/api/step', token: tokenMB, ip: IP_A,
    body: { slotPubkey: mbSlot, batches: [mkFrames(2), mkFrames(2), mkFrames(2), mkFrames(2)] },
  }));
  eq(mb2.status, 200, '13b partial-allowance clamp step -> 200');
  eq(mb2.json?.signatures?.length, 2, '13b clamps 4 batches to 2 affordable txs');
  eq(mb2.json?.framesCommitted, 4, '13b framesCommitted = first 2 batches x 2 frames');
  eq(mb2.json?.player?.txCredits, 0, '13b spends the 2 remaining credits');
  eq(MB.mock.sentTxs.length - sentBeforeClamp, 2, '13b sends only 2 txs');
  eq(parseStateAccount(fromBase64(mb2.json?.stateBase64 || '')).frameCount, frameBeforeClamp + 4, '13b state advanced 4 frames');
  eq(mb2.json?.signature, mb2.json?.signatures?.[1], '13b signature = signatures[1]');

  // 13b-mixed. Mixed-bucket clamp: tx_credits=2 AND free_state=1 (free_txs_used=357 -> 3 free left) sending 5 batches
  // clamps to active bucket (2 credits first, then 3 free txs on next step) without false 402 or forfeiting free txs.
  MB.sqlite.prepare('UPDATE players SET tx_credits = 2, free_state = 1, free_txs_used = 357 WHERE token_hash = ?').run(sha256Hex(tokenMB));
  const mbMix1 = await call(stepPost, makeCtx(MB.env, {
    method: 'POST', path: '/api/step', token: tokenMB, ip: IP_A,
    body: { slotPubkey: mbSlot, batches: [mkFrames(1), mkFrames(1), mkFrames(1), mkFrames(1), mkFrames(1)] },
  }));
  eq(mbMix1.status, 200, '13b-mixed drains 2 paid credits first -> 200');
  eq(mbMix1.json?.signatures?.length, 2, '13b-mixed clamps 5 batches to 2 paid credits');
  eq(mbMix1.json?.player?.txCredits, 0, '13b-mixed paid credits now 0');
  eq(mbMix1.json?.player?.freeState, 1, '13b-mixed preserves active free_state=1');
  eq(mbMix1.json?.player?.freeTxsLeft, 3, '13b-mixed preserves all 3 remaining free txs');
  const mbMix2 = await call(stepPost, makeCtx(MB.env, {
    method: 'POST', path: '/api/step', token: tokenMB, ip: IP_A,
    body: { slotPubkey: mbSlot, batches: [mkFrames(1), mkFrames(1), mkFrames(1), mkFrames(1), mkFrames(1)] },
  }));
  eq(mbMix2.status, 200, '13b-mixed next step drains 3 remaining free txs -> 200');
  eq(mbMix2.json?.signatures?.length, 3, '13b-mixed clamps 5 batches to 3 remaining free txs');
  eq(mbMix2.json?.player?.freeTxsLeft, 0, '13b-mixed freeTxsLeft now 0');

  // 13c. Mid-batch failure: 3 batches charged, #3 fails -> 1 credit refunded, 2 confirmed sigs returned.
  MB.sqlite.prepare('UPDATE players SET tx_credits = 5, free_state = 2 WHERE token_hash = ?').run(sha256Hex(tokenMB));
  const attemptsBeforeFail = MB.mock.sendAttempts;
  const sentBeforeFail = MB.mock.sentTxs.length;
  const frameBeforeFail = parseStateAccount(fromBase64(mbMix2.json?.stateBase64 || '')).frameCount;
  MB.mock.onSend = ({ attempt }) => {
    if (attempt === attemptsBeforeFail + 3) {
      MB.mock.failNextSend = { code: -32002, message: 'Transaction simulation failed: Program failed to complete' };
    }
  };
  const mb3 = await call(stepPost, makeCtx(MB.env, {
    method: 'POST', path: '/api/step', token: tokenMB, ip: IP_A,
    body: { slotPubkey: mbSlot, batches: [mkFrames(2), mkFrames(2), mkFrames(2)] },
  }));
  MB.mock.onSend = null;
  eq(mb3.status, 200, '13c mid-batch failure with partial confirms -> 200');
  eq(mb3.json?.ok, true, '13c ok=true');
  eq(mb3.json?.signatures?.length, 2, '13c returns the 2 confirmed signatures');
  eq(mb3.json?.framesCommitted, 4, '13c framesCommitted only confirmed frames');
  eq(mb3.json?.player?.txCredits, 3, '13c 5 credits - 3 charged + 1 refunded = 3');
  eq(dbPlayer(MB.sqlite, tokenMB).tx_credits, 3, '13c db tx_credits=3 after partial refund');
  eq(MB.mock.sentTxs.length - sentBeforeFail, 2, '13c only 2 txs landed');
  eq(MB.mock.sendAttempts - attemptsBeforeFail, 3, '13c third sub-batch attempted and failed once');
  eq(parseStateAccount(fromBase64(mb3.json?.stateBase64 || '')).frameCount, frameBeforeFail + 4, '13c state reflects confirmed 4 frames');
  deepEq(mb3.json?.signatures, MB.mock.sentTxs.slice(sentBeforeFail).map((t) => t.signature), '13c signatures match confirmed txs');

  // 13d. Jito atomic bundle fast-path: 4 sub-batches submitted via sendBundle with 1,000-lamport tip on last tx.
  const J = freshEnv({ poolSize: 1 });
  J.env.SOLANA_RPC_URL = 'https://mock-jito.rpc.local';
  J.env.JITO_BUNDLE_URL = 'https://jito.mock.local';
  J.mock.onStep = () => {};
  const tokenJ = 'n'.repeat(64);
  const jSlot = slotPubkeyFor(0);
  const jBoot = await call(bootPost, makeCtx(J.env, {
    method: 'POST', path: '/api/boot', token: tokenJ, ip: IP_A, body: { displayName: 'jito' },
  }));
  eq(jBoot.status, 200, '13d Jito env boot -> 200');
  const jFrameAfterBoot = parseStateAccount(fromBase64(jBoot.json?.stateBase64 || '')).frameCount;
  const jSentBefore = J.mock.sentTxs.length;
  const jAttemptsBefore = J.mock.sendAttempts;
  const jJitoBefore = J.mock.jitoCalls.length;
  const jStep = await call(stepPost, makeCtx(J.env, {
    method: 'POST', path: '/api/step', token: tokenJ, ip: IP_A,
    body: { slotPubkey: jSlot, batches: [mkFrames(2), mkFrames(2), mkFrames(2), mkFrames(2)] },
  }));
  eq(jStep.status, 200, '13d Jito bundle step -> 200');
  eq(jStep.json?.signatures?.length, 4, '13d returns 4 bundle signatures');
  eq(jStep.json?.framesCommitted, 8, '13d framesCommitted=8');
  eq(J.mock.jitoCalls.length - jJitoBefore, 1, '13d exactly one sendBundle call');
  const jitoCall = J.mock.jitoCalls[J.mock.jitoCalls.length - 1];
  eq(jitoCall.url, 'https://jito.mock.local', '13d sendBundle posted to JITO_BUNDLE_URL');
  eq(jitoCall.body.method, 'sendBundle', '13d JSON-RPC method=sendBundle');
  eq(jitoCall.body.id, 1, '13d JSON-RPC id=1');
  deepEq(jitoCall.body.params[1], { encoding: 'base64' }, '13d sendBundle encoding=base64');
  eq(jitoCall.body.params[0].length, 4, '13d bundle contains 4 base64 txs');
  eq(J.mock.sendAttempts, jAttemptsBefore, '13d no sendTransaction fallback on Jito success');
  eq(J.mock.sentTxs.length, jSentBefore, '13d no sendTransaction records on Jito success');
  eq(parseStateAccount(fromBase64(jStep.json?.stateBase64 || '')).frameCount, jFrameAfterBoot + 8, '13d state advanced 8 frames atomically');
  const bundledTxs = jitoCall.body.params[0].map((b64) => parseLegacyWire(fromBase64(b64)));
  const bundledSigs = bundledTxs.map((tx) => b58encode(tx.signatures[0]));
  deepEq(jStep.json?.signatures, bundledSigs, '13d response signatures match signed bundle txs');
  const bundledCuLimits = bundledTxs.map((tx) => readU32LE(tx.instructions[0].data, 1));
  eq(new Set(bundledCuLimits).size, 4, '13d bundle txs carry 4 distinct CU nonces');
  check(bundledCuLimits.every((v) => v <= 1_400_000 - 1 && v >= 1_400_000 - 32768), '13d bundle cuLimits in unique nonce range');
  check(bundledTxs.every((tx) => tx.recentBlockhash === BLOCKHASH), '13d bundle txs share cached blockhash');
  let tipAccount = null;
  for (let idx = 0; idx < bundledTxs.length; idx++) {
    const tx = bundledTxs[idx];
    eq(tx.instructions.length, idx === 3 ? 4 : 3, `13d bundle tx ${idx} instruction count`);
    eq(tx.instructions[0].programId, COMPUTE_BUDGET, `13d bundle tx ${idx} ix0 = ComputeBudget`);
    for (let k = 1; k <= 2; k++) {
      eq(tx.instructions[k].programId, DEFAULT_PROGRAM_ID, `13d bundle tx ${idx} ix${k} = gameboy program`);
      deepEq([...tx.instructions[k].data], [2, 0, 17000 & 0xff, (17000 >> 8) & 0xff, 0], `13d bundle tx ${idx} ix${k} StepFrame data`);
    }
    if (idx === 3) {
      const tipIx = tx.instructions[3];
      check(isSystemProgram(tipIx.programId), '13d last tx includes system transfer tip');
      eq(tipIx.keys[0].pubkey, sponsorKp.pubkey, '13d tip comes from sponsor');
      tipAccount = tipIx.keys[1].pubkey;
      check(JITO_TIP_ACCOUNTS.includes(tipAccount), '13d tip destination is a Jito tip account');
      eq(readU32LE(tipIx.data, 0), 2, '13d tip ix is SystemInstruction::Transfer');
      let tipLamports = 0n;
      for (let b = 0; b < 8; b++) tipLamports |= BigInt(tipIx.data[4 + b]) << BigInt(8 * b);
      check(tipLamports === 1000n, `13d tip is 1,000 lamports (got ${tipLamports})`);
    } else {
      check(tx.instructions.every((ix) => !isSystemProgram(ix.programId)), `13d bundle tx ${idx} carries no tip`);
    }
  }
  eq(J.mock.balanceOf(tipAccount), 1000, '13d tip account received 1,000 lamports');
  eq(jStep.json?.player?.freeTxsLeft, 355, '13d 4 bundle txs charge 4 free txs -> 355 left');

  // 13e. sendBundle HTTP 500 -> automatic sequential SolanaRpc fallback (no tips, 2 txs).
  J.mock.jitoHttpStatus = 500;
  const jSentBeforeFb = J.mock.sentTxs.length;
  const jAttemptsBeforeFb = J.mock.sendAttempts;
  const jJitoBeforeFb = J.mock.jitoCalls.length;
  const jFrameBeforeFb = parseStateAccount(fromBase64(jStep.json?.stateBase64 || '')).frameCount;
  const jFallback = await call(stepPost, makeCtx(J.env, {
    method: 'POST', path: '/api/step', token: tokenJ, ip: IP_A,
    body: { slotPubkey: jSlot, batches: [mkFrames(2), mkFrames(2)] },
  }));
  J.mock.jitoHttpStatus = 200;
  eq(jFallback.status, 200, '13e Jito HTTP 500 fallback step -> 200');
  eq(jFallback.json?.signatures?.length, 2, '13e fallback returns 2 sequential signatures');
  eq(jFallback.json?.framesCommitted, 4, '13e fallback framesCommitted=4');
  eq(J.mock.jitoCalls.length - jJitoBeforeFb, 1, '13e bundle attempt made before fallback');
  eq(J.mock.sendAttempts - jAttemptsBeforeFb, 2, '13e fallback sends 2 txs via sendTransaction');
  eq(J.mock.sentTxs.length - jSentBeforeFb, 2, '13e 2 fallback txs landed');
  eq(parseStateAccount(fromBase64(jFallback.json?.stateBase64 || '')).frameCount, jFrameBeforeFb + 4, '13e fallback state advanced 4 frames');
  const fbTxs = J.mock.sentTxs.slice(jSentBeforeFb);
  deepEq(jFallback.json?.signatures, fbTxs.map((t) => t.signature), '13e fallback signatures match sent txs');
  for (let i = 0; i < fbTxs.length; i++) {
    eq(fbTxs[i].instructions.length, 3, `13e fallback tx ${i} = CU + 2 StepFrames (no tip)`);
    check(fbTxs[i].instructions.every((ix) => !isSystemProgram(ix.programId)), `13e fallback tx ${i} has no Jito tip`);
  }
  const fbCuLimits = fbTxs.map((t) => readU32LE(t.instructions[0].data, 1));
  eq(new Set(fbCuLimits).size, 2, '13e fallback txs carry distinct CU nonces');

  // 13f. Jito HTTP 200 accepted bundle that never lands within 1.25s -> fallback re-sends IDENTICAL signed bytes/signatures.
  J.mock.jitoDropAcceptedBundle = true;
  const jSentBeforeDrop = J.mock.sentTxs.length;
  const jJitoBeforeDrop = J.mock.jitoCalls.length;
  const jDropRes = await call(stepPost, makeCtx(J.env, {
    method: 'POST', path: '/api/step', token: tokenJ, ip: IP_A,
    body: { slotPubkey: jSlot, batches: [mkFrames(2), mkFrames(2)] },
  }));
  J.mock.jitoDropAcceptedBundle = false;
  eq(jDropRes.status, 200, '13f Jito accepted-but-dropped bundle fallback -> 200');
  eq(J.mock.jitoCalls.length - jJitoBeforeDrop, 1, '13f sendBundle called once');
  const droppedBundleB64s = J.mock.jitoCalls[J.mock.jitoCalls.length - 1].body.params[0];
  const droppedBundleSigs = droppedBundleB64s.map((b64) => b58encode(parseLegacyWire(fromBase64(b64)).signatures[0]));
  const resentSigs = J.mock.sentTxs.slice(jSentBeforeDrop).map((t) => t.signature);
  deepEq(resentSigs, droppedBundleSigs, '13f sequential fallback re-sends IDENTICAL signatures (zero double-exec risk)');
  deepEq(jDropRes.json?.signatures, droppedBundleSigs, '13f response signatures match identical pre-signed bundle sigs');
});

// ===========================================================================
// 14. Pre-warmed Frame-265 title screen fast boot + background waitUntil prewarm
// ===========================================================================
await section('14. prewarmed Frame-265 fast boot + waitUntil', async () => {
  const canonicalSha = (full) => crypto.createHash('sha256')
    .update(concatBytes(full.subarray(0, 80), full.subarray(128, OFF_FB)))
    .digest('hex');

  // 14a. prewarmSlotToTitleScreen against a real-ROM-backed mock RPC.
  const P = freshEnv({ poolSize: 1, realGameBoy: true });
  P.env.SOLANA_RPC_URL = 'https://mock-prewarm.rpc.local';
  const tokenP = 'w'.repeat(64);
  const pSlot = slotPubkeyFor(0);
  let midLeasedBy = null;
  let midAvail = null;
  let midSends = 0;
  P.mock.onSend = async ({ attempt }) => {
    midSends++;
    if (attempt === 1) {
      midLeasedBy = dbSlot(P.sqlite, 0).leased_by;
      const st = await call(statusGet, makeCtx(P.env, { path: '/api/status', token: tokenP, ip: IP_B }));
      midAvail = st.json?.poolAvailable;
    }
  };
  const pre = await prewarmSlotToTitleScreen(P.env, { slotId: 0, statePubkey: pSlot });
  P.mock.onSend = null;
  eq(pre?.ok, true, '14a prewarmSlotToTitleScreen returns ok=true');
  eq(midSends, 22, '14a prewarm executes 22 deterministic batches');
  check(typeof midLeasedBy === 'string' && midLeasedBy.startsWith('__prewarm__:'), '14a prewarm claims slot with __prewarm__ sentinel');
  eq(midAvail, 1, '14a getPoolAvailable counts __prewarm__ slot as available');
  eq(dbSlot(P.sqlite, 0).leased_by, null, '14a prewarm clears sentinel after completing');
  eq(dbSlot(P.sqlite, 0).lease_expires_at, 0, '14a prewarm resets lease_expires_at=0');
  const pAcct = P.mock.accounts.get(pSlot);
  eq(pAcct?.data.length, COMPACT_STATE_SIZE, '14a prewarmed account stays 8,192 B compact');
  const pFull = unpackStateBytes(pAcct.data);
  eq(Number(new DataView(pFull.buffer).getBigUint64(OFF_FRAME_COUNT, true)), 265, '14a prewarm lands on Frame 265');
  eq(parseTetrisMetrics(pFull).ffe1, 0x07, '14a Frame 265 is the Tetris title screen (ffe1=0x07)');
  eq(canonicalSha(pFull), TETRIS_TITLE_FRAME265_SHA256, '14a prewarmed canonical SHA-256 matches TETRIS_TITLE_FRAME265_SHA256');
  const sponsorPubBytes = b58decode(sponsorKp.pubkey);
  let authMatch = true;
  for (let i = 0; i < 16; i++) if (pFull[112 + i] !== sponsorPubBytes[i]) authMatch = false;
  check(authMatch, '14a prewarmed StateAcct carries the sponsor authority prefix');

  // 14b. POST /api/boot detects the SHA-256 match and boots in 1 single transaction.
  P.mock.onStep = () => {};
  const pSentBeforeBoot = P.mock.sentTxs.length;
  const pAttemptsBeforeBoot = P.mock.sendAttempts;
  const pBoot = await call(bootPost, makeCtx(P.env, {
    method: 'POST', path: '/api/boot', token: tokenP, ip: IP_B, body: { displayName: 'pw' },
  }));
  eq(pBoot.status, 200, '14b fast boot from prewarmed cabinet -> 200');
  eq(pBoot.json?.prewarmed, true, '14b response prewarmed=true');
  eq(pBoot.json?.bootSignatures?.length, 1, '14b fast boot uses 1 transaction');
  eq(pBoot.json?.signature, pBoot.json?.bootSignatures?.[0], '14b signature = bootSignatures[0]');
  eq(P.mock.sentTxs.length - pSentBeforeBoot, 1, '14b exactly 1 tx sent');
  eq(P.mock.sendAttempts - pAttemptsBeforeBoot, 1, '14b exactly 1 sendTransaction attempt');
  const pBootTx = P.mock.sentTxs[pSentBeforeBoot];
  const pJitter = pBootTx.instructions.length - 1;
  check(pJitter >= 1 && pJitter <= 6, `14b fast boot advances 1..6 jitter frames (got ${pJitter})`);
  const pBootCu = readU32LE(pBootTx.instructions[0].data, 1);
  check(pBootCu <= 1_400_000 - 1 && pBootCu >= 1_400_000 - 32768, `14b fast boot uses unique CU nonce (${pBootCu})`);
  eq(P.mock.sendCalls[P.mock.sendCalls.length - 1].opts.skipPreflight, true, '14b fast boot sendTransaction skipPreflight=true');
  for (let k = 1; k <= pJitter; k++) {
    deepEq(
      [...pBootTx.instructions[k].data],
      [2, 0, 17000 & 0xff, (17000 >> 8) & 0xff, k === pJitter ? 1 : 0],
      `14b fast boot StepFrame ${k} data`,
    );
  }
  const pBootParsed = parseStateAccount(fromBase64(pBoot.json?.stateBase64 || ''));
  check(pBootParsed.frameCount >= 266 && pBootParsed.frameCount === 265 + pJitter, `14b boot frameCount=${pBootParsed.frameCount} = 265 + jitter`);
  eq(parseTetrisMetrics(pBootParsed.raw).ffe1, 0x07, '14b fast boot stays on title screen (ffe1=0x07)');
  eq(pBootParsed.romPubkey, TETRIS_ROM_PUBKEY, '14b fast boot state pins TETRIS_ROM_PUBKEY');
  eq(pBoot.json?.player?.freeTxsLeft, 359, '14b fast boot charges 1 tx');
  eq(pBoot.json?.player?.activeSlotPubkey, pSlot, '14b fast boot leases slot0');

  // A leased slot is busy for prewarm.
  const busyPre = await prewarmSlotToTitleScreen(P.env, { slotId: 0, statePubkey: pSlot });
  eq(busyPre?.ok, false, '14b prewarm on leased slot returns ok=false');
  eq(busyPre?.reason, 'busy', '14b prewarm on leased slot reason=busy');

  // 14c. Tamper safety: 1 modified WRAM byte breaks the SHA-256 match -> full cold 2-tx boot.
  const T = freshEnv({ poolSize: 1, stateSize: STATE_SIZE, realGameBoy: true });
  T.env.SOLANA_RPC_URL = 'https://mock-tamper.rpc.local';
  const tSlot = slotPubkeyFor(0);
  const preT = await prewarmSlotToTitleScreen(T.env, { slotId: 0, statePubkey: tSlot });
  eq(preT?.ok, true, '14c prewarm for tamper env -> ok=true');
  const tamperData = T.mock.accounts.get(tSlot).data;
  eq(tamperData.length, STATE_SIZE, '14c tamper env uses full 22,560 B account');
  eq(Number(new DataView(tamperData.buffer, tamperData.byteOffset, tamperData.byteLength).getBigUint64(OFF_FRAME_COUNT, true)), 265, '14c tamper env prewarm lands at frame 265');
  tamperData[OFF_WRAM + 0x20] ^= 0x01; // 1 byte of WRAM modified
  T.mock.onStep = () => {};
  const tSentBefore = T.mock.sentTxs.length;
  const tokenT = 'v'.repeat(64);
  const tBoot = await call(bootPost, makeCtx(T.env, {
    method: 'POST', path: '/api/boot', token: tokenT, ip: IP_C, body: { displayName: 'tamper' },
  }));
  eq(tBoot.status, 200, '14c tampered slot still boots (cold fallback) -> 200');
  eq(tBoot.json?.prewarmed, undefined, '14c tampered slot not treated as prewarmed');
  eq(tBoot.json?.bootSignatures?.length, 2, '14c tampered slot runs full 2-tx cold boot');
  eq(T.mock.sentTxs.length - tSentBefore, 2, '14c cold fallback sends 2 txs');
  const coldTx1 = T.mock.sentTxs[tSentBefore];
  eq(coldTx1.instructions.length, 4, '14c cold fallback Tx #1 = CU + Init + 2 StepFrames');
  eq(coldTx1.instructions[1].programId, DEFAULT_PROGRAM_ID, '14c cold fallback Tx #1 ix1 = gameboy program');
  deepEq([...coldTx1.instructions[1].data], [0], '14c cold fallback Tx #1 includes IX_INIT');
  const tBootParsed = parseStateAccount(fromBase64(tBoot.json?.stateBase64 || ''));
  eq(tBootParsed.frameCount, 7, '14c cold fallback lands at frame 7');
  eq(parseTetrisMetrics(tBootParsed.raw).ffe1, 0x25, '14c cold fallback lands on visible Tetris screen (ffe1=0x25)');

  // 14d. POST /api/release schedules background prewarm via context.waitUntil; next boot is fast.
  const W = freshEnv({ poolSize: 1, realGameBoy: true });
  delete W.env.DISABLE_PREWARM;
  W.env.SOLANA_RPC_URL = 'https://mock-waituntil.rpc.local';
  W.mock.onStep = () => {};
  const tokenW = 'x'.repeat(64);
  const wSlot = slotPubkeyFor(0);
  const wBoot = await call(bootPost, makeCtx(W.env, {
    method: 'POST', path: '/api/boot', token: tokenW, ip: IP_A, body: { displayName: 'wait' },
  }));
  eq(wBoot.status, 200, '14d initial cold boot -> 200');
  const wPending = [];
  const wRel = await call(releasePost, makeCtx(W.env, {
    method: 'POST', path: '/api/release', token: tokenW, ip: IP_A, body: {},
    waitUntil: (p) => wPending.push(p),
  }));
  eq(wRel.status, 200, '14d release -> 200');
  eq(wRel.json?.released, true, '14d release released=true');
  eq(wPending.length, 1, '14d release schedules 1 prewarm via waitUntil');
  await Promise.all(wPending);
  eq(dbSlot(W.sqlite, 0).leased_by, null, '14d background prewarm cleans up sentinel');
  const wFull = unpackStateBytes(W.mock.accounts.get(wSlot).data);
  eq(Number(new DataView(wFull.buffer).getBigUint64(OFF_FRAME_COUNT, true)), 265, '14d release prewarm reaches frame 265');
  eq(canonicalSha(wFull), TETRIS_TITLE_FRAME265_SHA256, '14d release prewarm matches title-screen SHA-256');
  const tokenW2 = 'y'.repeat(64);
  const wBoot2 = await call(bootPost, makeCtx(W.env, {
    method: 'POST', path: '/api/boot', token: tokenW2, ip: IP_B, body: { displayName: 'fast2' },
  }));
  eq(wBoot2.status, 200, '14d boot after release-prewarm -> 200');
  eq(wBoot2.json?.prewarmed, true, '14d boot after release-prewarm uses fast path');
  eq(wBoot2.json?.bootSignatures?.length, 1, '14d boot after release-prewarm uses 1 tx');

  // 14e. Game Over step schedules background prewarm via context.waitUntil.
  const G = freshEnv({ poolSize: 1 });
  delete G.env.DISABLE_PREWARM;
  G.env.SOLANA_RPC_URL = 'https://mock-gameover.rpc.local';
  const tokenG = 'z'.repeat(64);
  const gSlot = slotPubkeyFor(0);
  const gBoot = await call(bootPost, makeCtx(G.env, {
    method: 'POST', path: '/api/boot', token: tokenG, ip: IP_A, body: { displayName: 'go' },
  }));
  eq(gBoot.status, 200, '14e Game Over env boot -> 200');
  G.sqlite.prepare('UPDATE pool_slots SET in_game_seen = 1 WHERE slot_id = 0').run();
  G.mock.onStep = ({ state }) => writeTetrisState(state, { score: [0x00, 0x00, 0x00], lines: [0x00, 0x00], level: 0x00, hramC0: 0x37, ffe1: 0x04 });
  const gPending = [];
  const gOver = await call(stepPost, makeCtx(G.env, {
    method: 'POST', path: '/api/step', token: tokenG, ip: IP_A,
    body: { slotPubkey: gSlot, frames: [{ joypadMask: 0, maxInsns: 25000, renderPpu: 1 }] },
    waitUntil: (p) => gPending.push(p),
  }));
  G.mock.onStep = () => {};
  eq(gOver.status, 200, '14e Game Over step -> 200');
  eq(gOver.json?.tetris?.gameOver, true, '14e Game Over recognized');
  eq(gPending.length, 1, '14e Game Over schedules 1 prewarm via waitUntil');
  await Promise.all(gPending);
  eq(dbSlot(G.sqlite, 0).leased_by, null, '14e Game Over background prewarm cleans up sentinel');
  const gFull = unpackStateBytes(G.mock.accounts.get(gSlot).data);
  eq(Number(new DataView(gFull.buffer).getBigUint64(OFF_FRAME_COUNT, true)), 265, '14e Game Over prewarm advances cabinet to frame 265');
});

// ===========================================================================
// 15. Bit Hopper metrics parser + multi-game config contract
// ===========================================================================
await section('15. bit_hopper config + parser unit checks', async () => {
  eq(HOPPER_ROM_PUBKEY, '4tY8WZZ7uLVqmhoaddxEWnPevg6LmeNytHaA1kvqqDWa', 'DEFAULT_HOPPER_ROM_PUBKEY exact pubkey');
  eq(b58decode(HOPPER_ROM_PUBKEY).length, 32, 'DEFAULT_HOPPER_ROM_PUBKEY decodes to 32 bytes');
  deepEq(
    HOPPER_OFFSETS,
    {
      MAGIC0: OFF_WRAM,
      MAGIC1: OFF_WRAM + 1,
      PHASE: OFF_WRAM + 2,
      SCORE: OFF_WRAM + 4,
      CHIPS: OFF_WRAM + 8,
      SPEED: OFF_WRAM + 10,
    },
    'HOPPER_OFFSETS exact WRAM offsets',
  );

  const cfg0 = resolveConfig({});
  eq(cfg0.tetrisRomPubkey, TETRIS_ROM_PUBKEY, 'resolveConfig keeps tetrisRomPubkey default');
  eq(cfg0.hopperRomPubkey, HOPPER_ROM_PUBKEY, 'resolveConfig adds hopperRomPubkey default');
  eq(cfg0.programId, DEFAULT_PROGRAM_ID, 'resolveConfig keeps programId default');
  eq(cfg0.signerRomPubkey, DEFAULT_SIGNER_ROM_PUBKEY, 'resolveConfig keeps signerRomPubkey default');
  const cfgEnv = resolveConfig({ HOPPER_ROM_PUBKEY: DEFAULT_SIGNER_ROM_PUBKEY, TETRIS_ROM_PUBKEY: DEFAULT_SIGNER_ROM_PUBKEY });
  eq(cfgEnv.hopperRomPubkey, DEFAULT_SIGNER_ROM_PUBKEY, 'resolveConfig honors HOPPER_ROM_PUBKEY');
  eq(cfgEnv.tetrisRomPubkey, DEFAULT_SIGNER_ROM_PUBKEY, 'resolveConfig honors TETRIS_ROM_PUBKEY');

  const make = () => new Uint8Array(STATE_SIZE);
  const sentinel = {
    score: null,
    lines: 0,
    chips: 0,
    level: 1,
    phase: 0,
    inActiveGameplay: false,
    isGameOverScreen: false,
  };
  throwsLike(
    () => parseHopperMetrics(new Uint8Array(STATE_SIZE - 1)),
    /Invalid StateAcct length/,
    'parseHopperMetrics rejects short buffer',
  );

  // Magic mismatch -> non-gameplay null sentinel even if phase/score bytes are populated.
  deepEq(parseHopperMetrics(make()), sentinel, 'hopper magic 0x0000 -> null sentinel');
  const wrongMagic = make();
  wrongMagic[HOPPER_OFFSETS.MAGIC0] = 0x42;
  wrongMagic[HOPPER_OFFSETS.MAGIC1] = 0x58; // 'BX'
  wrongMagic[HOPPER_OFFSETS.PHASE] = 0x01;
  wrongMagic[HOPPER_OFFSETS.SCORE] = 9000;
  deepEq(parseHopperMetrics(wrongMagic), sentinel, 'hopper wrong magic ignores phase/score -> null sentinel');

  // Title screen (phase 0, magic 'BH').
  const title = make();
  writeHopperState(title, { phase: 0, score: 0, chips: 0, speed: 0 });
  deepEq(
    parseHopperMetrics(title),
    { score: 0, lines: 0, chips: 0, level: 1, phase: 0, inActiveGameplay: false, isGameOverScreen: false },
    'hopper title phase 0 (speed 0 -> level 1)',
  );

  // Active gameplay (phase 1) with u32 score, u16 chips, speed level.
  const active = make();
  writeHopperState(active, { phase: 1, score: 123456, chips: 0x1234, speed: 3 });
  deepEq(
    parseHopperMetrics(active),
    { score: 123456, lines: 0x1234, chips: 0x1234, level: 3, phase: 1, inActiveGameplay: true, isGameOverScreen: false },
    'hopper active phase 1 decodes u32 score + u16 chips + speed',
  );

  const activeNoSpeed = make();
  writeHopperState(activeNoSpeed, { phase: 1, score: 1, chips: 1, speed: 0 });
  eq(parseHopperMetrics(activeNoSpeed).level, 1, 'hopper active speed 0 clamps to level 1');

  // Score clamp at 999,999.
  writeHopperState(active, { phase: 1, score: 999999, chips: 1, speed: 1 });
  eq(parseHopperMetrics(active).score, 999999, 'hopper score 999,999 preserved');
  writeHopperState(active, { phase: 1, score: 1_000_000, chips: 1, speed: 1 });
  eq(parseHopperMetrics(active).score, 999999, 'hopper score > 999,999 clamped to 999,999');
  writeHopperState(active, { phase: 1, score: 0xffffffff, chips: 1, speed: 1 });
  eq(parseHopperMetrics(active).score, 999999, 'hopper uint32 max clamped to 999,999');

  // Game Over screen (phase 2).
  const gameOver = make();
  writeHopperState(gameOver, { phase: 2, score: 450, chips: 7, speed: 2 });
  deepEq(
    parseHopperMetrics(gameOver),
    { score: 450, lines: 7, chips: 7, level: 2, phase: 2, inActiveGameplay: false, isGameOverScreen: true },
    'hopper Game Over phase 2',
  );
});

// ===========================================================================
// 16. Bit Hopper full run: 1-tx boot, independent leaderboards, wallet merge
// ===========================================================================
await section('16. bit_hopper full run + separate leaderboards + wallet merge', async () => {
  const H = freshEnv({ poolSize: 2 });
  const tokenH = 'n'.repeat(64);
  const tokenH2 = 'r'.repeat(64);
  const walletH = senderX.pubkey;
  const slot0H = slotPubkeyFor(0);

  // Paid player with 10 credits so both games run without free-run coupling.
  const regH = await call(registerWalletPost, makeCtx(H.env, {
    method: 'POST', path: '/api/register-wallet', token: tokenH, ip: IP_A,
    body: { senderWallet: walletH, displayName: 'grok' },
  }));
  eq(regH.status, 200, '16 register wallet -> 200');
  eq(regH.json?.player?.activeCartId, null, '16 new player activeCartId=null');
  deepEq(regH.json?.player?.gameBests, {
    tetris: { bestScore: 0, bestLines: 0, bestLevel: 0, bestTxSig: null },
    bit_hopper: { bestScore: 0, bestLines: 0, bestLevel: 0, bestTxSig: null },
  }, '16 new player gameBests zeros for both games');
  await H.mock.addDeposit(senderX, 50_000, { blockTime: Math.floor(Date.now() / 1000), label: 'hopper-dep' });
  const topH = await call(checkTopupPost, makeCtx(H.env, { method: 'POST', path: '/api/check-topup', token: tokenH, body: {} }));
  eq(topH.json?.player?.txCredits, 10, '16 player has 10 credits');

  // 16a. Baseline Tetris run sets players.best_score = 4,321 (5 lines, level 2).
  H.mock.onStep = ({ state }) => writeTetrisState(state, {
    score: [0x21, 0x43, 0x00], lines: [0x05, 0x00], level: 0x02, hramC0: 0x37, ffe1: 0x00,
  });
  const tBoot = await call(bootPost, makeCtx(H.env, {
    method: 'POST', path: '/api/boot', token: tokenH, ip: IP_A, body: { cartId: 'tetris', displayName: 'grok' },
  }));
  eq(tBoot.status, 200, '16a tetris boot -> 200');
  eq(tBoot.json?.cartId, 'tetris', '16a tetris boot response cartId=tetris');
  eq(tBoot.json?.bootSignatures?.length, 2, '16a tetris boot keeps 2-tx fast-forward');
  const tSlot = tBoot.json?.slotPubkey;
  eq(tSlot, slot0H, '16a tetris boot claims slot0');
  const tStep = await call(stepPost, makeCtx(H.env, {
    method: 'POST', path: '/api/step', token: tokenH, ip: IP_A,
    body: { slotPubkey: tSlot, frames: [{ joypadMask: 0, maxInsns: 25000, renderPpu: 1 }] },
  }));
  eq(tStep.status, 200, '16a tetris gameplay step -> 200');
  eq(tStep.json?.cartId, 'tetris', '16a tetris step response cartId=tetris');
  deepEq(tStep.json?.tetris, { score: 4321, lines: 5, level: 2, gameOver: false, freeRunJustEnded: false, runBestScore: 4321 }, '16a tetris metrics 4321/5/2');
  const tetrisBestSig = tStep.json?.signature;
  eq(tStep.json?.player?.bestScore, 4321, '16a players.best_score=4321');
  eq(tStep.json?.player?.bestTxSig, tetrisBestSig, '16a players.best_tx_sig=tetris sig');
  eq(tStep.json?.player?.activeCartId, 'tetris', '16a activeCartId=tetris');
  eq(tStep.json?.player?.gameBests?.tetris?.bestScore, 4321, '16a gameBests.tetris.bestScore=4321');
  const tetrisRow = H.sqlite.prepare("SELECT * FROM player_game_scores WHERE token_hash = ? AND cart_id = 'tetris'").get(sha256Hex(tokenH));
  eq(tetrisRow?.best_score, 4321, '16a player_game_scores has tetris row 4321');
  eq(tetrisRow?.best_lines, 5, '16a tetris row best_lines=5');
  eq(tetrisRow?.best_level, 2, '16a tetris row best_level=2');
  eq(tetrisRow?.best_tx_sig, tetrisBestSig, '16a tetris row best_tx_sig=tetris sig');

  // Release the cabinet so Bit Hopper boots on the same (slot 0) cabinet.
  const tRel = await call(releasePost, makeCtx(H.env, {
    method: 'POST', path: '/api/release', token: tokenH, ip: IP_A, body: {},
  }));
  eq(tRel.status, 200, '16a release tetris slot -> 200');
  eq(tRel.json?.released, true, '16a release released=true');
  eq(tRel.json?.player?.activeCartId, null, '16a released player activeCartId=null');

  // 16b. Bit Hopper boot: 1 single tx (Init + 2 StepFrames), pins HOPPER_ROM_PUBKEY.
  H.mock.onStep = ({ state }) => writeHopperState(state, { phase: 0, score: 0, chips: 0, speed: 0 });
  const sentBeforeHopperBoot = H.mock.sentTxs.length;
  const hBoot = await call(bootPost, makeCtx(H.env, {
    method: 'POST', path: '/api/boot', token: tokenH, ip: IP_A, body: { cartId: 'bit_hopper', displayName: 'grok' },
  }));
  eq(hBoot.status, 200, '16b bit_hopper boot -> 200');
  eq(hBoot.json?.ok, true, '16b bit_hopper boot ok=true');
  eq(hBoot.json?.cartId, 'bit_hopper', '16b boot response cartId=bit_hopper');
  eq(hBoot.json?.slotPubkey, slot0H, '16b bit_hopper boot claims slot0');
  eq(hBoot.json?.bootSignatures?.length, 1, '16b bit_hopper boot returns 1 bootSignature');
  eq(hBoot.json?.signature, hBoot.json?.bootSignatures?.[0], '16b bit_hopper boot signature = bootSignatures[0]');
  eq(hBoot.json?.prewarmed, undefined, '16b bit_hopper boot not marked prewarmed');
  eq(H.mock.sentTxs.length - sentBeforeHopperBoot, 1, '16b bit_hopper boot sends exactly 1 tx');
  const hBootTx = H.mock.sentTxs[sentBeforeHopperBoot];
  eq(hBootTx.instructions.length, 4, '16b bit_hopper boot tx has 4 instructions (CU + Init + 2 StepFrame)');
  eq(hBootTx.instructions[0].programId, COMPUTE_BUDGET, '16b bit_hopper boot ix0 ComputeBudget');
  eq(readU32LE(hBootTx.instructions[0].data, 1), 1_400_000, '16b bit_hopper boot cuLimit=1,400,000');
  eq(hBootTx.instructions[1].programId, DEFAULT_PROGRAM_ID, '16b bit_hopper boot ix1 gameboy program');
  deepEq([...hBootTx.instructions[1].data], [0], '16b bit_hopper boot ix1 IX_INIT');
  deepEq(hBootTx.instructions[1].keys.map((k) => k.pubkey), [HOPPER_ROM_PUBKEY, slot0H, sponsorKp.pubkey], '16b initIx pins hopperRomPubkey [rom, state, sponsor]');
  deepEq([...hBootTx.instructions[2].data], [2, 0, 25000 & 0xff, (25000 >> 8) & 0xff, 0], '16b bit_hopper boot ix2 StepFrame [2, joy=0, 25000, render=0]');
  deepEq([...hBootTx.instructions[3].data], [2, 0, 25000 & 0xff, (25000 >> 8) & 0xff, 1], '16b bit_hopper boot ix3 StepFrame [2, joy=0, 25000, render=1]');
  deepEq(hBootTx.instructions[2].keys.map((k) => k.pubkey), [HOPPER_ROM_PUBKEY, slot0H, sponsorKp.pubkey], '16b StepFrame uses hopperRomPubkey');
  const hBootBytes = fromBase64(hBoot.json?.stateBase64 || '');
  eq(hBootBytes.length, COMPACT_STATE_SIZE, '16b bit_hopper boot state stays 8,192 B compact');
  const hBootParsed = parseStateAccount(hBootBytes);
  eq(hBootParsed.frameCount, 2, '16b bit_hopper boot lands on Frame 2');
  eq(hBootParsed.romPubkey, HOPPER_ROM_PUBKEY, '16b bit_hopper boot StateAcct pins hopperRomPubkey');
  const hBootMetrics = parseHopperMetrics(hBootParsed.raw);
  eq(hBootMetrics.phase, 0, '16b bit_hopper boot on title screen (phase 0)');
  eq(hBootMetrics.inActiveGameplay, false, '16b bit_hopper boot not active gameplay');
  eq(dbSlot(H.sqlite, 0).cart_id, 'bit_hopper', '16b slot0 cart_id=bit_hopper');
  eq(dbSlot(H.sqlite, 0).leased_by, sha256Hex(tokenH), '16b slot0 leased by tokenH');
  eq(hBoot.json?.player?.activeSlotPubkey, slot0H, '16b player.activeSlotPubkey=slot0');
  eq(hBoot.json?.player?.activeCartId, 'bit_hopper', '16b player.activeCartId=bit_hopper');
  eq(hBoot.json?.player?.txCredits, 7, '16b bit_hopper boot consumes 1 credit -> 7');
  eq(hBoot.json?.player?.bestScore, 4321, '16b tetris bestScore preserved after hopper boot');
  eq(hBoot.json?.player?.bestTxSig, tetrisBestSig, '16b tetris bestTxSig preserved after hopper boot');
  deepEq(hBoot.json?.player?.gameBests?.bit_hopper, { bestScore: 0, bestLines: 0, bestLevel: 0, bestTxSig: null }, '16b gameBests.bit_hopper starts zeros');

  // 16c. Title-screen step (phase 0): no score recorded, Tetris best untouched.
  H.mock.onStep = ({ state }) => writeHopperState(state, { phase: 0, score: 0, chips: 0, speed: 0 });
  const hStepTitle = await call(stepPost, makeCtx(H.env, {
    method: 'POST', path: '/api/step', token: tokenH, ip: IP_A,
    body: { slotPubkey: slot0H, frames: [{ joypadMask: 0x10, maxInsns: 25000, renderPpu: 1 }] },
  }));
  eq(hStepTitle.status, 200, '16c bit_hopper title step -> 200');
  eq(hStepTitle.json?.cartId, 'bit_hopper', '16c step response cartId=bit_hopper');
  deepEq(hStepTitle.json?.tetris, { score: 0, lines: 0, level: 1, gameOver: false, freeRunJustEnded: false, runBestScore: 0 }, '16c title step metrics');
  eq(hStepTitle.json?.player?.bestScore, 4321, '16c tetris bestScore untouched by title step');
  eq(hStepTitle.json?.player?.gameBests?.bit_hopper?.bestScore, 0, '16c gameBests.bit_hopper still 0');
  eq(H.sqlite.prepare("SELECT COUNT(*) AS n FROM player_game_scores WHERE token_hash = ? AND cart_id = 'bit_hopper'").get(sha256Hex(tokenH)).n, 0, '16c no bit_hopper row before active gameplay');
  eq(parseStateAccount(fromBase64(hStepTitle.json?.stateBase64 || '')).frameCount, 3, '16c bit_hopper step advanced to Frame 3');

  // 16d. Active gameplay multi-frame step: score/chips/speed recorded in player_game_scores only.
  const hopperScript = [
    (s) => writeHopperState(s, { phase: 1, score: 250, chips: 3, speed: 2 }),
    (s) => writeHopperState(s, { phase: 1, score: 500, chips: 4, speed: 2 }),
    (s) => writeHopperState(s, { phase: 1, score: 900, chips: 6, speed: 3 }),
  ];
  let hopperIdx = 0;
  H.mock.onStep = ({ state }) => {
    hopperScript[Math.min(hopperIdx, hopperScript.length - 1)](state);
    hopperIdx++;
  };
  const sentBeforeHopperStep = H.mock.sentTxs.length;
  const hStepPlay = await call(stepPost, makeCtx(H.env, {
    method: 'POST', path: '/api/step', token: tokenH, ip: IP_A,
    body: {
      slotPubkey: slot0H,
      frames: [
        { joypadMask: 0, maxInsns: 25000, renderPpu: 1 },
        { joypadMask: 0, maxInsns: 25000, renderPpu: 1 },
        { joypadMask: 0, maxInsns: 25000, renderPpu: 1 },
      ],
    },
  }));
  eq(hStepPlay.status, 200, '16d bit_hopper active step -> 200');
  eq(hStepPlay.json?.cartId, 'bit_hopper', '16d active step cartId=bit_hopper');
  eq(hStepPlay.json?.framesCommitted, 3, '16d active step framesCommitted=3');
  deepEq(hStepPlay.json?.tetris, { score: 900, lines: 6, level: 3, gameOver: false, freeRunJustEnded: false, runBestScore: 900 }, '16d active step maps hopper score/chips/speed to tetris view');
  const hopperSig = hStepPlay.json?.signature;
  eq(H.mock.sentTxs.length - sentBeforeHopperStep, 1, '16d 3 hopper frames run in 1 tx');
  const hStepTx = H.mock.sentTxs[sentBeforeHopperStep];
  eq(hStepTx.instructions.length, 4, '16d hopper step tx = CU + 3 StepFrame');
  deepEq(hStepTx.instructions[1].keys.map((k) => k.pubkey), [HOPPER_ROM_PUBKEY, slot0H, sponsorKp.pubkey], '16d hopper StepFrame uses hopperRomPubkey');
  eq(parseStateAccount(fromBase64(hStepPlay.json?.stateBase64 || '')).frameCount, 6, '16d hopper frames 4..6 committed');
  eq(hStepPlay.json?.player?.bestScore, 4321, '16d players.best_score NOT clobbered by hopper score 900');
  eq(hStepPlay.json?.player?.bestLines, 5, '16d players.best_lines stays tetris 5');
  eq(hStepPlay.json?.player?.bestLevel, 2, '16d players.best_level stays tetris 2');
  eq(hStepPlay.json?.player?.bestTxSig, tetrisBestSig, '16d players.best_tx_sig stays tetris sig');
  deepEq(hStepPlay.json?.player?.gameBests?.bit_hopper, { bestScore: 900, bestLines: 6, bestLevel: 3, bestTxSig: hopperSig }, '16d gameBests.bit_hopper=900/6/3');
  deepEq(hStepPlay.json?.player?.gameBests?.tetris, { bestScore: 4321, bestLines: 5, bestLevel: 2, bestTxSig: tetrisBestSig }, '16d gameBests.tetris unchanged');
  const hopperRow1 = H.sqlite.prepare("SELECT * FROM player_game_scores WHERE token_hash = ? AND cart_id = 'bit_hopper'").get(sha256Hex(tokenH));
  eq(hopperRow1?.best_score, 900, '16d player_game_scores bit_hopper best_score=900');
  eq(hopperRow1?.best_lines, 6, '16d player_game_scores bit_hopper best_lines=6 (chips)');
  eq(hopperRow1?.best_level, 3, '16d player_game_scores bit_hopper best_level=3');
  eq(hopperRow1?.best_tx_sig, hopperSig, '16d player_game_scores bit_hopper best_tx_sig=step sig');
  eq(hopperRow1?.best_state_pubkey, slot0H, '16d player_game_scores bit_hopper best_state_pubkey=slot0');
  check(hopperRow1?.updated_at > 0, '16d player_game_scores bit_hopper updated_at set');
  eq(dbPlayer(H.sqlite, tokenH).best_score, 4321, '16d db players.best_score still 4321');

  // 16e. Lower-score active frame does not regress the stored best.
  H.mock.onStep = ({ state }) => writeHopperState(state, { phase: 1, score: 100, chips: 2, speed: 1 });
  const hStepLow = await call(stepPost, makeCtx(H.env, {
    method: 'POST', path: '/api/step', token: tokenH, ip: IP_A,
    body: { slotPubkey: slot0H, frames: [{ joypadMask: 0, maxInsns: 25000, renderPpu: 1 }] },
  }));
  eq(hStepLow.status, 200, '16e hopper lower-score step -> 200');
  deepEq(hStepLow.json?.tetris, { score: 100, lines: 2, level: 1, gameOver: false, freeRunJustEnded: false, runBestScore: 900 }, '16e runBestScore stays 900');
  deepEq(hStepLow.json?.player?.gameBests?.bit_hopper, { bestScore: 900, bestLines: 6, bestLevel: 3, bestTxSig: hopperSig }, '16e gameBests.bit_hopper not regressed');
  eq(hStepLow.json?.player?.bestScore, 4321, '16e players.best_score still 4321');

  // 16f. Game Over (phase 2): releases cabinet, records final peak, keeps Tetris best separate.
  H.mock.onStep = ({ state }) => writeHopperState(state, { phase: 2, score: 950, chips: 7, speed: 3 });
  const hGameOver = await call(stepPost, makeCtx(H.env, {
    method: 'POST', path: '/api/step', token: tokenH, ip: IP_A,
    body: { slotPubkey: slot0H, frames: [{ joypadMask: 0, maxInsns: 25000, renderPpu: 1 }] },
  }));
  eq(hGameOver.status, 200, '16f bit_hopper Game Over step -> 200');
  eq(hGameOver.json?.cartId, 'bit_hopper', '16f Game Over response cartId=bit_hopper');
  deepEq(hGameOver.json?.tetris, { score: 950, lines: 7, level: 3, gameOver: true, freeRunJustEnded: false, runBestScore: 950 }, '16f Game Over metrics 950/7/3');
  const hopperGameOverSig = hGameOver.json?.signature;
  eq(hGameOver.json?.poolAvailable, 2, '16f Game Over returns slot to pool (poolAvailable=2)');
  eq(hGameOver.json?.player?.activeSlotPubkey, null, '16f Game Over clears activeSlotPubkey');
  eq(hGameOver.json?.player?.activeCartId, null, '16f Game Over clears activeCartId');
  eq(hGameOver.json?.player?.txCredits, 3, '16f hopper run consumed credits (boot + 3 steps + game over) -> 3');
  eq(hGameOver.json?.player?.bestScore, 4321, '16f players.best_score still 4321 after hopper Game Over');
  eq(hGameOver.json?.player?.bestLines, 5, '16f players.best_lines still 5');
  deepEq(hGameOver.json?.player?.gameBests?.bit_hopper, { bestScore: 950, bestLines: 7, bestLevel: 3, bestTxSig: hopperGameOverSig }, '16f gameBests.bit_hopper updated to Game Over peak 950/7/3');
  eq(dbPlayer(H.sqlite, tokenH).best_score, 4321, '16f db players.best_score still 4321');
  const hopperRow2 = H.sqlite.prepare("SELECT * FROM player_game_scores WHERE token_hash = ? AND cart_id = 'bit_hopper'").get(sha256Hex(tokenH));
  eq(hopperRow2?.best_score, 950, '16f db bit_hopper row best_score=950');
  eq(hopperRow2?.best_lines, 7, '16f db bit_hopper row best_lines=7');
  eq(hopperRow2?.best_level, 3, '16f db bit_hopper row best_level=3');
  eq(hopperRow2?.best_tx_sig, hopperGameOverSig, '16f db bit_hopper row best_tx_sig=game over sig');
  const releasedH = dbSlot(H.sqlite, 0);
  eq(releasedH.leased_by, null, '16f Game Over releases slot0');
  eq(releasedH.cart_id, null, '16f Game Over clears slot0 cart_id');
  eq(releasedH.lease_expires_at, 0, '16f Game Over resets lease_expires_at');
  eq(releasedH.in_game_seen, 0, '16f Game Over resets in_game_seen');
  eq(releasedH.run_best_score, 0, '16f Game Over resets run_best_score');
  eq(releasedH.last_tx_sig, hopperGameOverSig, '16f Game Over keeps final tx sig on slot');

  // 16g. Separate leaderboards: ?game=bit_hopper vs default Tetris.
  const lbH = await call(leaderboardGet, makeCtx(H.env, { path: '/api/leaderboard?game=bit_hopper', token: null }));
  eq(lbH.status, 200, '16g bit_hopper leaderboard -> 200');
  eq(lbH.json?.ok, true, '16g bit_hopper leaderboard ok=true');
  eq(lbH.json?.game, 'bit_hopper', '16g bit_hopper leaderboard game=bit_hopper');
  eq(lbH.json?.sponsorPubkey, sponsorKp.pubkey, '16g bit_hopper leaderboard sponsorPubkey');
  eq(lbH.json?.entries?.length, 1, '16g bit_hopper leaderboard has 1 entry');
  const hEntry = lbH.json?.entries?.[0] || {};
  eq(hEntry.rank, 1, '16g bit_hopper entry rank 1');
  eq(hEntry.displayName, 'grok', '16g bit_hopper entry displayName grok');
  eq(hEntry.senderWallet, walletH, '16g bit_hopper entry senderWallet');
  eq(hEntry.walletShort, shortWallet(walletH), '16g bit_hopper entry walletShort');
  eq(hEntry.score, 950, '16g bit_hopper entry score 950');
  eq(hEntry.lines, 7, '16g bit_hopper entry lines 7');
  eq(hEntry.level, 3, '16g bit_hopper entry level 3');
  eq(hEntry.txSig, hopperGameOverSig, '16g bit_hopper entry txSig=game over sig');
  eq(hEntry.statePubkey, slot0H, '16g bit_hopper entry statePubkey=slot0');
  check(typeof hEntry.updatedAt === 'number' && hEntry.updatedAt > 0, '16g bit_hopper entry updatedAt');

  const lbTDefault = await call(leaderboardGet, makeCtx(H.env, { path: '/api/leaderboard', token: null }));
  eq(lbTDefault.status, 200, '16g default leaderboard -> 200');
  eq(lbTDefault.json?.game, 'tetris', '16g default leaderboard game=tetris');
  eq(lbTDefault.json?.entries?.length, 1, '16g tetris leaderboard has 1 entry');
  eq(lbTDefault.json?.entries?.[0]?.score, 4321, '16g tetris leaderboard score=4321 (separate from hopper 950)');
  eq(lbTDefault.json?.entries?.[0]?.lines, 5, '16g tetris leaderboard lines=5');
  eq(lbTDefault.json?.entries?.[0]?.level, 2, '16g tetris leaderboard level=2');
  eq(lbTDefault.json?.entries?.[0]?.txSig, tetrisBestSig, '16g tetris leaderboard txSig=tetris sig');
  eq(lbTDefault.json?.entries?.[0]?.statePubkey, slot0H, '16g tetris leaderboard statePubkey=slot0');

  const lbTExplicit = await call(leaderboardGet, makeCtx(H.env, { path: '/api/leaderboard?game=tetris', token: null }));
  eq(lbTExplicit.json?.game, 'tetris', '16g explicit ?game=tetris game=tetris');
  deepEq(lbTExplicit.json?.entries, lbTDefault.json?.entries, '16g explicit tetris leaderboard matches default');
  const lbUnknown = await call(leaderboardGet, makeCtx(H.env, { path: '/api/leaderboard?game=not_a_game', token: null }));
  eq(lbUnknown.status, 400, '16g unknown ?game -> 400');
  eq(lbUnknown.json?.ok, false, '16g unknown ?game ok=false');

  // 16h. Wallet recovery merges both per-game rows, keeping the higher best_score per cart_id.
  H.sqlite.prepare(
    `INSERT INTO player_game_scores (token_hash, cart_id, best_score, best_lines, best_level, best_tx_sig, best_state_pubkey, updated_at)
     VALUES (?, 'tetris', 100, 1, 1, 'sig-low-tetris', 'pk-low-tetris', 111)`
  ).run(sha256Hex(tokenH2));
  H.sqlite.prepare(
    `INSERT INTO player_game_scores (token_hash, cart_id, best_score, best_lines, best_level, best_tx_sig, best_state_pubkey, updated_at)
     VALUES (?, 'bit_hopper', 1200, 9, 4, 'sig-high-hopper', 'pk-high-hopper', 222)`
  ).run(sha256Hex(tokenH2));
  const nowRec = Math.floor(Date.now() / 1000);
  const recMsg = new TextEncoder().encode(`gameboy.hrmt.cc recover ${walletH} ${nowRec}`);
  const recSig = toBase64(new Uint8Array(await crypto.subtle.sign('Ed25519', senderX.privateKey, recMsg)));
  const recoveredH = await call(registerWalletPost, makeCtx(H.env, {
    method: 'POST', path: '/api/register-wallet', token: tokenH2, ip: IP_B,
    body: { senderWallet: walletH, recoverSignatureBase64: recSig, recoverTimestamp: nowRec },
  }));
  eq(recoveredH.status, 200, '16h wallet recovery -> 200');
  eq(recoveredH.json?.player?.senderWallet, walletH, '16h recovered player owns wallet');
  eq(recoveredH.json?.player?.displayName, 'grok', '16h recovered player keeps displayName grok');
  eq(recoveredH.json?.player?.bestScore, 4321, '16h recovered players.best_score=4321 (higher tetris)');
  eq(recoveredH.json?.player?.bestTxSig, tetrisBestSig, '16h recovered players.best_tx_sig=tetris sig');
  deepEq(recoveredH.json?.player?.gameBests?.tetris, { bestScore: 4321, bestLines: 5, bestLevel: 2, bestTxSig: tetrisBestSig }, '16h gameBests.tetris keeps higher 4321 over 100');
  deepEq(recoveredH.json?.player?.gameBests?.bit_hopper, { bestScore: 1200, bestLines: 9, bestLevel: 4, bestTxSig: 'sig-high-hopper' }, '16h gameBests.bit_hopper keeps higher 1200 over 950');
  eq(H.sqlite.prepare('SELECT COUNT(*) AS n FROM player_game_scores WHERE token_hash = ?').get(sha256Hex(tokenH)).n, 0, '16h old owner game score rows deleted');
  eq(H.sqlite.prepare('SELECT COUNT(*) AS n FROM player_game_scores WHERE token_hash = ?').get(sha256Hex(tokenH2)).n, 2, '16h recovered owner has 2 game score rows');

  const lbAfterMerge = await call(leaderboardGet, makeCtx(H.env, { path: '/api/leaderboard?game=bit_hopper', token: null }));
  eq(lbAfterMerge.json?.entries?.length, 1, '16h bit_hopper leaderboard still 1 entry after merge');
  eq(lbAfterMerge.json?.entries?.[0]?.score, 1200, '16h bit_hopper leaderboard shows merged higher score 1200');
  eq(lbAfterMerge.json?.entries?.[0]?.displayName, 'grok', '16h bit_hopper leaderboard joins recovered player displayName');
  eq(lbAfterMerge.json?.entries?.[0]?.senderWallet, walletH, '16h bit_hopper leaderboard joins recovered wallet');

  // 16i. Legacy SQLite fixture (only 0001_arcade.sql applied) self-heals player_game_scores.
  const LEG = freshEnv({ poolSize: 1, withGameScoresMigration: false });
  const tokenLeg = 'l'.repeat(64);
  const legSlot = slotPubkeyFor(0);
  eq(LEG.sqlite.prepare("SELECT name FROM sqlite_master WHERE type = 'table' AND name = 'player_game_scores'").get(), undefined, '16i legacy fixture starts without player_game_scores');
  const legStatus = await call(statusGet, makeCtx(LEG.env, { path: '/api/status', token: tokenLeg, ip: IP_A }));
  eq(legStatus.status, 200, '16i status on legacy fixture -> 200');
  eq(legStatus.json?.player?.gameBests?.bit_hopper?.bestScore, 0, '16i status lazily creates schema and returns gameBests');
  const legLb = await call(leaderboardGet, makeCtx(LEG.env, { path: '/api/leaderboard?game=bit_hopper', token: null }));
  eq(legLb.status, 200, '16i bit_hopper leaderboard on legacy fixture -> 200');
  deepEq(legLb.json?.entries, [], '16i legacy fixture bit_hopper leaderboard empty');
  LEG.mock.onStep = ({ state }) => writeHopperState(state, { phase: 0, score: 0, chips: 0, speed: 0 });
  const legBoot = await call(bootPost, makeCtx(LEG.env, {
    method: 'POST', path: '/api/boot', token: tokenLeg, ip: IP_A, body: { cartId: 'bit_hopper', displayName: 'legacy' },
  }));
  eq(legBoot.status, 200, '16i bit_hopper boot on legacy fixture -> 200');
  // Simulate a cabinet whose table vanished mid-life: the step must recreate it and retry.
  LEG.sqlite.exec('DROP TABLE player_game_scores');
  LEG.mock.onStep = ({ state }) => writeHopperState(state, { phase: 1, score: 777, chips: 5, speed: 2 });
  const legStep = await call(stepPost, makeCtx(LEG.env, {
    method: 'POST', path: '/api/step', token: tokenLeg, ip: IP_A,
    body: { slotPubkey: legSlot, frames: [{ joypadMask: 0, maxInsns: 25000, renderPpu: 1 }] },
  }));
  eq(legStep.status, 200, '16i bit_hopper step self-heals missing player_game_scores -> 200');
  eq(legStep.json?.player?.gameBests?.bit_hopper?.bestScore, 777, '16i step records hopper best 777 after schema retry');
  const legLb2 = await call(leaderboardGet, makeCtx(LEG.env, { path: '/api/leaderboard?game=bit_hopper', token: null }));
  eq(legLb2.json?.entries?.[0]?.score, 777, '16i leaderboard shows 777 after schema retry');
});

// ===========================================================================
// 17. Bit Hopper real-ROM boot/gameplay, prewarm skip, and Game Over re-warm
// ===========================================================================
await section('17. bit_hopper real ROM + prewarm skip + Game Over re-warm', async () => {
  // 17a. Real 2 KB Bit Hopper ROM: 1-tx boot, title -> active play -> Game Over.
  const REAL = freshEnv({ poolSize: 1, realGameBoy: true });
  REAL.env.SOLANA_RPC_URL = 'https://mock-hopper-real.rpc.local';
  const tokenReal = 'p'.repeat(64);
  const rb = await call(bootPost, makeCtx(REAL.env, {
    method: 'POST', path: '/api/boot', token: tokenReal, ip: IP_A, body: { cartId: 'bit_hopper', displayName: 'hopper' },
  }));
  eq(rb.status, 200, '17a real-ROM bit_hopper boot -> 200');
  eq(rb.json?.cartId, 'bit_hopper', '17a boot cartId=bit_hopper');
  eq(rb.json?.bootSignatures?.length, 1, '17a real-ROM bit_hopper boot uses 1 tx');
  eq(REAL.mock.sentTxs.length, 1, '17a real-ROM bit_hopper boot sends 1 tx');
  const rbParsed = parseStateAccount(fromBase64(rb.json?.stateBase64 || ''));
  eq(rbParsed.frameCount, 2, '17a real-ROM boot lands at Frame 2');
  eq(rbParsed.romPubkey, HOPPER_ROM_PUBKEY, '17a real-ROM boot pins hopperRomPubkey');
  eq(rbParsed.raw[HOPPER_OFFSETS.MAGIC0], 0x42, '17a real ROM writes magic 0x42');
  eq(rbParsed.raw[HOPPER_OFFSETS.MAGIC1], 0x48, '17a real ROM writes magic 0x48');
  const rbMetrics = parseHopperMetrics(rbParsed.raw);
  eq(rbMetrics.phase, 0, '17a real ROM boot on title (phase 0)');
  eq(rbMetrics.inActiveGameplay, false, '17a real ROM boot not active gameplay');
  eq(rbMetrics.level, 1, '17a real ROM boot level 1');

  // Drive the real ROM with the trace joypad masks: A at frame 7 starts play; A at frame 88 clears a chip;
  // Game Over hits at frame 129. Frames 1-2 were already executed by boot, so start at frame 3.
  const joyForFrame = (frame) => (frame === 7 || frame === 88 ? 0x10 : 0x00);
  const stepRealFrames = async (startFrame, count) => {
    const frames = Array.from({ length: count }, (_, i) => ({
      joypadMask: joyForFrame(startFrame + i),
      maxInsns: 25000,
      renderPpu: i === count - 1 ? 1 : 0,
    }));
    return call(stepPost, makeCtx(REAL.env, {
      method: 'POST', path: '/api/step', token: tokenReal, ip: IP_A,
      body: { slotPubkey: slotPubkeyFor(0), frames },
    }));
  };
  let realSig = null;
  const realOutcomes = [];
  for (let start = 3; start < 115; start += 16) {
    const res = await stepRealFrames(start, 16);
    eq(res.status, 200, `17a real-ROM hopper step frames ${start}..${start + 15} -> 200`);
    eq(res.json?.cartId, 'bit_hopper', `17a step frames ${start}..${start + 15} cartId=bit_hopper`);
    realOutcomes.push(res);
    realSig = res.json?.signature;
  }
  // Frame 18: active gameplay after the frame-7 A press.
  deepEq(realOutcomes[0].json?.tetris, { score: 1, lines: 0, level: 1, gameOver: false, freeRunJustEnded: false, runBestScore: 1 }, '17a real ROM frame 18 active gameplay (score 1)');
  eq(parseStateAccount(fromBase64(realOutcomes[0].json?.stateBase64 || '')).frameCount, 18, '17a real ROM frameCount=18');
  // Frame 34: score 4.
  deepEq(realOutcomes[1].json?.tetris, { score: 4, lines: 0, level: 1, gameOver: false, freeRunJustEnded: false, runBestScore: 4 }, '17a real ROM frame 34 score 4');
  // Frame 82: score 12, still no chips before the frame-88 jump.
  deepEq(realOutcomes[4].json?.tetris, { score: 12, lines: 0, level: 1, gameOver: false, freeRunJustEnded: false, runBestScore: 12 }, '17a real ROM frame 82 score 12 chips 0');
  // Frame 114: chip collected -> score 42, chips 1.
  deepEq(realOutcomes[6].json?.tetris, { score: 42, lines: 1, level: 1, gameOver: false, freeRunJustEnded: false, runBestScore: 42 }, '17a real ROM frame 114 score 42 chips 1');
  const realChipSig = realOutcomes[6].json?.signature;
  deepEq(realOutcomes[6].json?.player?.gameBests?.bit_hopper, { bestScore: 42, bestLines: 1, bestLevel: 1, bestTxSig: realChipSig }, '17a real ROM gameBests.bit_hopper=42/1/1');
  eq(realOutcomes[6].json?.player?.bestScore, 0, '17a real ROM hopper run leaves players.best_score=0');
  // Frame 130: Game Over -> slot released, leaderboard entry recorded.
  const realOver = await stepRealFrames(115, 16);
  eq(realOver.status, 200, '17a real-ROM hopper Game Over step -> 200');
  deepEq(realOver.json?.tetris, { score: 45, lines: 1, level: 2, gameOver: true, freeRunJustEnded: true, runBestScore: 45 }, '17a real ROM Game Over 45/1/2');
  eq(realOver.json?.poolAvailable, 1, '17a real ROM Game Over releases slot0');
  eq(realOver.json?.player?.activeSlotPubkey, null, '17a real ROM Game Over clears activeSlotPubkey');
  eq(realOver.json?.player?.activeCartId, null, '17a real ROM Game Over clears activeCartId');
  eq(realOver.json?.player?.bestScore, 0, '17a real ROM hopper Game Over leaves players.best_score=0');
  deepEq(realOver.json?.player?.gameBests?.bit_hopper, { bestScore: 45, bestLines: 1, bestLevel: 2, bestTxSig: realOver.json?.signature }, '17a real ROM gameBests.bit_hopper updated to 45/1/2');
  eq(dbSlot(REAL.sqlite, 0).leased_by, null, '17a real ROM db slot0 released');
  const lbRealH = await call(leaderboardGet, makeCtx(REAL.env, { path: '/api/leaderboard?game=bit_hopper', token: null }));
  eq(lbRealH.json?.entries?.length, 1, '17a real ROM bit_hopper leaderboard has 1 entry');
  eq(lbRealH.json?.entries?.[0]?.score, 45, '17a real ROM bit_hopper leaderboard score=45');
  eq(lbRealH.json?.entries?.[0]?.lines, 1, '17a real ROM bit_hopper leaderboard lines=1');
  eq(lbRealH.json?.entries?.[0]?.level, 2, '17a real ROM bit_hopper leaderboard level=2');
  eq(lbRealH.json?.entries?.[0]?.displayName, 'hopper', '17a real ROM bit_hopper leaderboard displayName=hopper');
  deepEq(lbRealH.json?.entries?.[0]?.txSig, realOver.json?.signature, '17a real ROM bit_hopper leaderboard txSig=game over sig');
  const lbRealT = await call(leaderboardGet, makeCtx(REAL.env, { path: '/api/leaderboard', token: null }));
  deepEq(lbRealT.json?.entries, [], '17a real ROM tetris leaderboard stays empty');
  check(typeof realSig === 'string' && realSig.length > 0, '17a real ROM steps returned signatures');

  // 17b. A pre-warmed Tetris Frame-265 cabinet still boots Bit Hopper cold in 1 tx (skips prewarm check).
  const PRE = freshEnv({ poolSize: 1, realGameBoy: true });
  PRE.env.SOLANA_RPC_URL = 'https://mock-hopper-prewarm.rpc.local';
  const preSlot = slotPubkeyFor(0);
  const preH = await prewarmSlotToTitleScreen(PRE.env, { slotId: 0, statePubkey: preSlot });
  eq(preH?.ok, true, '17b tetris prewarm -> ok=true');
  const preFull = unpackStateBytes(PRE.mock.accounts.get(preSlot).data);
  eq(Number(new DataView(preFull.buffer, preFull.byteOffset, preFull.byteLength).getBigUint64(OFF_FRAME_COUNT, true)), 265, '17b prewarm landed at Tetris Frame 265');
  PRE.mock.onStep = () => {};
  const sentBeforePreBoot = PRE.mock.sentTxs.length;
  const preBoot = await call(bootPost, makeCtx(PRE.env, {
    method: 'POST', path: '/api/boot', token: `${'w'.repeat(63)}h`, ip: IP_B, body: { cartId: 'bit_hopper', displayName: 'hopfast' },
  }));
  eq(preBoot.status, 200, '17b bit_hopper boot on prewarmed slot -> 200');
  eq(preBoot.json?.cartId, 'bit_hopper', '17b response cartId=bit_hopper');
  eq(preBoot.json?.prewarmed, undefined, '17b bit_hopper skips Tetris Frame-265 prewarm fast path');
  eq(preBoot.json?.bootSignatures?.length, 1, '17b bit_hopper boot uses 1 tx');
  eq(PRE.mock.sentTxs.length - sentBeforePreBoot, 1, '17b exactly 1 tx sent');
  const preBootTx = PRE.mock.sentTxs[sentBeforePreBoot];
  eq(preBootTx.instructions.length, 4, '17b bit_hopper boot tx = CU + Init + 2 StepFrame');
  deepEq([...preBootTx.instructions[1].data], [0], '17b bit_hopper boot re-inits state (IX_INIT)');
  deepEq(preBootTx.instructions[1].keys.map((k) => k.pubkey), [HOPPER_ROM_PUBKEY, preSlot, sponsorKp.pubkey], '17b bit_hopper re-init pins hopperRomPubkey');
  const preParsed = parseStateAccount(fromBase64(preBoot.json?.stateBase64 || ''));
  eq(preParsed.frameCount, 2, '17b bit_hopper boot lands at Frame 2 (not Frame 265+jitter)');
  eq(preParsed.romPubkey, HOPPER_ROM_PUBKEY, '17b state pins hopperRomPubkey');
  eq(parseHopperMetrics(preParsed.raw).phase, 0, '17b bit_hopper boot state is title screen');

  // 17c. Bit Hopper Game Over still schedules background pre-warm to Tetris Frame 265.
  const HG = freshEnv({ poolSize: 1 });
  delete HG.env.DISABLE_PREWARM;
  HG.env.SOLANA_RPC_URL = 'https://mock-hopper-gameover.rpc.local';
  const tokenHG = `${'z'.repeat(63)}h`;
  const hgSlot = slotPubkeyFor(0);
  HG.mock.onStep = ({ state }) => writeHopperState(state, { phase: 0, score: 0, chips: 0, speed: 0 });
  const hgBoot = await call(bootPost, makeCtx(HG.env, {
    method: 'POST', path: '/api/boot', token: tokenHG, ip: IP_A, body: { cartId: 'bit_hopper', displayName: 'hopgo' },
  }));
  eq(hgBoot.status, 200, '17c bit_hopper boot -> 200');
  eq(hgBoot.json?.slotPubkey, hgSlot, '17c bit_hopper boot claims slot0');
  HG.mock.onStep = ({ state }) => writeHopperState(state, { phase: 1, score: 300, chips: 4, speed: 2 });
  const hgPlay = await call(stepPost, makeCtx(HG.env, {
    method: 'POST', path: '/api/step', token: tokenHG, ip: IP_A,
    body: { slotPubkey: hgSlot, frames: [{ joypadMask: 0, maxInsns: 25000, renderPpu: 1 }] },
  }));
  eq(hgPlay.status, 200, '17c bit_hopper active step -> 200');
  eq(hgPlay.json?.cartId, 'bit_hopper', '17c active step cartId=bit_hopper');
  eq(dbSlot(HG.sqlite, 0).in_game_seen, 1, '17c active hopper step sets in_game_seen=1');
  HG.mock.onStep = ({ state }) => writeHopperState(state, { phase: 2, score: 300, chips: 4, speed: 2 });
  const hgPending = [];
  const hgOver = await call(stepPost, makeCtx(HG.env, {
    method: 'POST', path: '/api/step', token: tokenHG, ip: IP_A,
    body: { slotPubkey: hgSlot, frames: [{ joypadMask: 0, maxInsns: 25000, renderPpu: 1 }] },
    waitUntil: (p) => hgPending.push(p),
  }));
  eq(hgOver.status, 200, '17c bit_hopper Game Over -> 200');
  eq(hgOver.json?.cartId, 'bit_hopper', '17c Game Over cartId=bit_hopper');
  eq(hgOver.json?.tetris?.gameOver, true, '17c Game Over recognized');
  eq(hgPending.length, 1, '17c bit_hopper Game Over schedules 1 prewarm via waitUntil');
  HG.mock.onStep = () => {};
  await Promise.all(hgPending);
  eq(dbSlot(HG.sqlite, 0).leased_by, null, '17c background prewarm cleans up sentinel');
  const hgFull = unpackStateBytes(HG.mock.accounts.get(hgSlot).data);
  eq(Number(new DataView(hgFull.buffer, hgFull.byteOffset, hgFull.byteLength).getBigUint64(OFF_FRAME_COUNT, true)), 265, '17c freed cabinet re-warms to Tetris Frame 265');
});

// ---------------------------------------------------------------------------
// Report raw pass/fail counts
// ---------------------------------------------------------------------------
console.log(`\npassed: ${passed}`);
console.log(`failed: ${failed}`);
if (failed > 0) {
  console.error('\nFailures:');
  for (const f of failures) console.error(` - ${f}`);
  process.exit(1);
}
console.log('PASS');
