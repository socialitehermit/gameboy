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
import { readFileSync } from 'node:fs';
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
  parseStateAccount,
  TETRIS_OFFSETS,
  DEFAULT_TETRIS_ROM_PUBKEY as TETRIS_ROM_PUBKEY,
  DEFAULT_PROGRAM_ID,
  DEFAULT_SIGNER_ROM_PUBKEY,
  LAMPORTS_PER_TX_CREDIT,
  FREE_ATTEMPT_MAX_TXS,
  LEASE_TTL_SEC,
  STATE_SIZE,
  COMPACT_STATE_SIZE,
  OFF_FB,
  OFF_ROM_PUBKEY,
  OFF_FRAME_COUNT,
  OFF_TOTAL_INSNS,
  OFF_LAST_INSNS,
  OFF_LAST_HALT_FF,
  OFF_INITIALIZED,
  unpackStateBytes,
} from '../functions/_lib/solana.js';
import { packCompactState } from '../docs/gb.js';

import { onRequestGet as statusGet } from '../functions/api/status.js';
import { onRequestPost as registerWalletPost } from '../functions/api/register-wallet.js';
import { onRequestPost as checkTopupPost } from '../functions/api/check-topup.js';
import { onRequestPost as bootPost } from '../functions/api/boot.js';
import { onRequestPost as stepPost } from '../functions/api/step.js';
import { onRequestGet as leaderboardGet } from '../functions/api/leaderboard.js';

import {
  WALLET_LINKED_ERROR,
  FREE_CLAIMED_IP_ERROR,
  FREE_ATTEMPT_OVER_ERROR,
  POOL_BUSY_ERROR,
} from '../functions/_lib/arcade.js';

const HERE = path.dirname(fileURLToPath(import.meta.url));
const MIGRATION_PATH = path.resolve(HERE, '../migrations/0001_arcade.sql');

const COMPUTE_BUDGET = 'ComputeBudget111111111111111111111111111111';
const SYSTEM_PROGRAM = '11111111111111111111111111111111';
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
    this.failNextSend = null;
    this.txFetchCount = 0;
    this.sigFetchCount = 0;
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
    if (this.failNextSend) {
      const f = this.failNextSend;
      this.failNextSend = null;
      throw new MockRpcError(f.code ?? -32002, f.message ?? 'Transaction simulation failed', f.data ?? null);
    }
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
        const full = new Uint8Array(STATE_SIZE);
        full.set(new TextEncoder().encode('GBDMG001'), 0);
        full[OFF_INITIALIZED] = 1;
        full.set(b58decode(romPk), OFF_ROM_PUBKEY);
        full.set(b58decode(this.sponsorPubkey), 112); // OFF_AUTH_16
        acct.data = compactAcct ? packCompactState(full, COMPACT_STATE_SIZE) : full;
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
        const dv = new DataView(full.buffer, full.byteOffset, full.byteLength);
        const frame = Number(dv.getBigUint64(OFF_FRAME_COUNT, true)) + 1;
        dv.setBigUint64(OFF_FRAME_COUNT, BigInt(frame), true);
        if (this.onStep) {
          this.onStep({ state: full, statePubkey: statePk, rom: romPk, joypadMask, maxInsns, renderPpu, frame });
        }
        if (compactAcct) acct.data = packCompactState(full, COMPACT_STATE_SIZE);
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
    this.sentTxs.push({ signature, record, ...parsed });
    this.sendCalls.push({ opts: { ...(opts || {}) }, signature });
    return signature;
  }

  async handle(method, params) {
    switch (method) {
      case 'getLatestBlockhash':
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
        return this.txs.get(params[0]) || null;
      }
      case 'sendTransaction':
        return this.handleSendTransaction(params[0], params[1]);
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
globalThis.fetch = async (_url, init) => {
  if (!ACTIVE_MOCK) throw new Error('No active mock RPC');
  const body = JSON.parse(init.body);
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

function freshEnv({ poolSize = 6, ipSalt = 'test-salt', withSecret = true, stateSize = COMPACT_STATE_SIZE } = {}) {
  const sqlite = new DatabaseSync(':memory:');
  sqlite.exec(readFileSync(MIGRATION_PATH, 'utf8'));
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
  mock.addRomAccount(DEFAULT_SIGNER_ROM_PUBKEY);
  const env = {
    DB: db,
    SOLANA_RPC_URL: 'https://mock.rpc.local',
    PROGRAM_ID: DEFAULT_PROGRAM_ID,
    SIGNER_ROM_PUBKEY: DEFAULT_SIGNER_ROM_PUBKEY,
    TETRIS_ROM_PUBKEY,
    IP_HASH_SALT: ipSalt,
  };
  if (withSecret) env.SPONSOR_SECRET_KEY = sponsorSecret;
  ACTIVE_MOCK = mock;
  return { sqlite, db, mock, env };
}

function makeCtx(env, { method = 'GET', path = '/', token = null, ip = IP_A, body, rawBody } = {}) {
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
    waitUntil() {},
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
  eq(r.json?.freeMaxTxs, 180, 'freeMaxTxs=180');
  eq(r.json?.poolTotal, 6, 'poolTotal=6');
  eq(r.json?.poolAvailable, 6, 'poolAvailable=6');
  eq(r.json?.player?.freeState, 0, 'new visitor freeState=0');
  eq(r.json?.player?.freeTxsLeft, 180, 'new visitor freeTxsLeft=180');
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

await section('2. free boot claims slot 0', async () => {
  setMainScript([
    (s) => writeTetrisState(s, { score: [0x99, 0x99, 0x99], lines: [0x9a, 0x00], level: 0x09, hramC0: 0x77, ffe1: 0x01 }),
  ]);

  const badCart = await call(bootPost, makeCtx(mainEnv, { method: 'POST', path: '/api/boot', token: TOKEN_A, body: { cartId: 'not_a_cart' } }));
  eq(badCart.status, 400, 'boot invalid cartId -> 400');

  const badJson = await call(bootPost, makeCtx(mainEnv, { method: 'POST', path: '/api/boot', token: TOKEN_A, rawBody: '{not json' }));
  eq(badJson.status, 400, 'boot malformed JSON -> 400');

  const r = await call(bootPost, makeCtx(mainEnv, { method: 'POST', path: '/api/boot', token: TOKEN_A, ip: IP_A, body: { cartId: 'tetris' } }));
  eq(r.status, 200, 'boot tetris -> 200');
  eq(r.json?.ok, true, 'boot ok=true');
  bootSig = r.json?.signature;
  bootSlot = r.json?.slotPubkey;
  eq(bootSlot, SLOT0, 'boot claims pool slot 0');
  check(typeof bootSig === 'string' && b58decode(bootSig).length === 64, 'boot signature is a 64-byte base58 signature');

  const stateBytes = fromBase64(r.json?.stateBase64 || '');
  eq(stateBytes.length, COMPACT_STATE_SIZE, 'boot stateBase64 decodes to 8,192 B compact Zero-RLE StateAcct');
  eq(mainMock.accounts.get(SLOT0)?.data.length, COMPACT_STATE_SIZE, 'on-chain slot0 account is 8,192 B compact');
  const parsed = parseStateAccount(stateBytes);
  eq(parsed.compact, true, 'boot StateAcct compact=true');
  eq(parsed.raw.length, STATE_SIZE, 'parseStateAccount unpacks compact state to 22,560 B');
  eq(parsed.initialized, 1, 'boot StateAcct initialized=1');
  eq(parsed.frameCount, 1, 'boot StateAcct frameCount=1');
  eq(parsed.romPubkey, TETRIS_ROM_PUBKEY, 'boot StateAcct pins TETRIS_ROM_PUBKEY at offset 80');

  eq(r.json?.player?.freeState, 1, 'boot player.freeState=1');
  eq(r.json?.player?.freeTxsLeft, 179, 'boot player.freeTxsLeft=179');
  eq(r.json?.player?.activeSlotPubkey, SLOT0, 'boot player.activeSlotPubkey=slot0');
  eq(r.json?.player?.canPlay, true, 'boot player.canPlay=true');
  eq(r.json?.player?.txCredits, 0, 'boot did not consume credits');

  const row = dbPlayer(mainSqlite, TOKEN_A);
  eq(row.free_state, 1, 'db free_state=1');
  eq(row.free_txs_used, 1, 'db free_txs_used=1');
  const slot = dbSlot(mainSqlite, 0);
  eq(slot.leased_by, sha256Hex(TOKEN_A), 'slot0 leased_by=sha256(A)');
  eq(slot.cart_id, 'tetris', 'slot0 cart_id=tetris');
  eq(slot.in_game_seen, 0, 'slot0 in_game_seen=0');
  check(slot.lease_expires_at >= Math.floor(Date.now() / 1000) + LEASE_TTL_SEC - 5, 'slot0 lease TTL refreshed');

  // IPs are hashed with the salt, never stored raw.
  const claim = mainSqlite.prepare('SELECT * FROM ip_free_claims').get();
  eq(claim?.ip_hash, sha256Hex(IP_A + 'test-salt'), 'ip_hash = sha256(ip + salt)');
  check(!JSON.stringify(claim).includes(IP_A), 'raw IP absent from ip_free_claims');

  // Verify the exact 3-account ABI of the boot transaction.
  eq(mainMock.sentTxs.length, 1, 'one boot tx sent');
  const tx = mainMock.sentTxs[0];
  eq(tx.header.numRequiredSignatures, 1, 'boot tx requires 1 signature (sponsor deduped)');
  eq(tx.signatures.length, 1, 'boot tx carries 1 signature');
  eq(tx.accountKeys[0], sponsorKp.pubkey, 'sponsor is fee payer at account index 0');
  eq(tx.accountKeys.filter((k) => k === sponsorKp.pubkey).length, 1, 'sponsor appears exactly once in account keys');
  eq(tx.instructions.length, 3, 'boot tx has 3 instructions');
  eq(tx.instructions[0].programId, COMPUTE_BUDGET, 'boot ix0 = ComputeBudget');
  eq(tx.instructions[0].data[0], 2, 'boot ix0 SetComputeUnitLimit discriminator');
  eq(readU32LE(tx.instructions[0].data, 1), 1_200_000, 'boot cuLimit = 1,200,000');
  eq(tx.instructions[1].programId, DEFAULT_PROGRAM_ID, 'boot ix1 = gameboy program');
  deepEq([...tx.instructions[1].data], [0], 'boot ix1 data = [0x00]');
  deepEq(tx.instructions[1].keys.map((k) => k.pubkey), [TETRIS_ROM_PUBKEY, SLOT0, sponsorKp.pubkey], 'initIx 3 accounts [rom, state, sponsor]');
  deepEq(tx.instructions[1].keys.map((k) => [k.isSigner, k.isWritable]), [[false, false], [false, true], [true, true]], 'initIx account flags (sponsor signer+writable as fee payer)');
  eq(tx.instructions[2].programId, DEFAULT_PROGRAM_ID, 'boot ix2 = gameboy program');
  deepEq([...tx.instructions[2].data], [2, 0, 25000 & 0xff, (25000 >> 8) & 0xff, 1], 'boot StepFrame data [2, bootJoy=0, 25000, renderPpu=1]');
  deepEq(tx.instructions[2].keys.map((k) => k.pubkey), [TETRIS_ROM_PUBKEY, SLOT0, sponsorKp.pubkey], 'stepFrameIx 3 accounts [rom, state, sponsor]');

  const st = await call(statusGet, makeCtx(mainEnv, { path: '/api/status', token: TOKEN_A, ip: IP_A }));
  eq(st.json?.poolAvailable, 5, 'status poolAvailable=5 after boot');
  eq(st.json?.player?.activeSlotPubkey, SLOT0, 'status activeSlotPubkey=slot0');
});

await section('3. same-IP incognito free claim blocked', async () => {
  const beforeTxs = mainMock.sentTxs.length;
  const r1 = await call(bootPost, makeCtx(mainEnv, { method: 'POST', path: '/api/boot', token: TOKEN_B, ip: IP_A, body: { cartId: 'tetris' } }));
  eq(r1.status, 402, 'same-IP incognito boot -> 402');
  eq(r1.json?.ok, false, '402 ok=false');
  eq(r1.json?.code, 'NEED_TOPUP', '402 code=NEED_TOPUP');
  eq(r1.json?.error, FREE_CLAIMED_IP_ERROR, '402 exact same-IP message');
  eq(dbPlayer(mainSqlite, TOKEN_B)?.free_state, 2, 'incognito player free_state set to 2');
  eq(dbPlayer(mainSqlite, TOKEN_B)?.free_txs_used, 0, 'incognito player free_txs_used=0');
  eq(mainMock.sentTxs.length, beforeTxs, 'no tx sent for blocked incognito');
  eq(dbSlot(mainSqlite, 0).leased_by, sha256Hex(TOKEN_A), 'slot0 still leased by A');

  const r2 = await call(bootPost, makeCtx(mainEnv, { method: 'POST', path: '/api/boot', token: TOKEN_B, ip: IP_A, body: { cartId: 'tetris' } }));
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
  deepEq(r1.json?.tetris, { score: 123456, lines: 0, level: 9, gameOver: false, freeRunJustEnded: false }, 'decoy tetris metrics (invalid BCD lines -> 0)');
  eq(r1.json?.player?.bestScore, 0, 'decoy score not recorded before in_game_seen');
  eq(r1.json?.player?.bestTxSig, null, 'decoy bestTxSig stays null');
  eq(r1.json?.player?.freeState, 1, 'decoy freeState stays 1');
  eq(r1.json?.player?.freeTxsLeft, 178, 'step 4a freeTxsLeft=178');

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
  deepEq(r2.json?.tetris, { score: 12450, lines: 18, level: 2, gameOver: false, freeRunJustEnded: false }, 'gameplay tetris metrics 12450/18/2');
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
  eq(e1.displayName, 'Anonymous', 'leaderboard anonymous displayName fallback');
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
  deepEq(r3.json?.tetris, { score: 12450, lines: 18, level: 2, gameOver: true, freeRunJustEnded: true }, 'game over tetris metrics + freeRunJustEnded');
  eq(r3.json?.player?.freeState, 2, 'player freeState=2 after game over');
  eq(r3.json?.player?.freeTxsLeft, 0, 'player freeTxsLeft=0 after game over');
  eq(r3.json?.player?.bestTxSig, sigStepGameplay, 'game over does not overwrite bestTxSig');
  eq(r3.json?.player?.canPlay, false, 'canPlay=false after free run ends');
  eq(dbPlayer(mainSqlite, TOKEN_A).free_txs_used, 4, 'free_txs_used = boot + 3 steps = 4');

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
  eq(recovered.json?.player?.activeSlotPubkey, SLOT0, 'recovered player inherits active lease');

  eq(dbPlayer(mainSqlite, TOKEN_A), undefined, 'old token row removed after rotation');
  eq(dbPlayer(mainSqlite, TOKEN_C)?.sender_wallet, walletA, 'new token row owns wallet');
  eq(dbSlot(mainSqlite, 0).leased_by, sha256Hex(TOKEN_C), 'pool_slots.leased_by rotated to new token');

  // Old browser session is now a brand-new player (same IP still claimed -> cannot free-play).
  const oldStatus = await call(statusGet, makeCtx(mainEnv, { path: '/api/status', token: TOKEN_A, ip: IP_A }));
  eq(oldStatus.json?.player?.senderWallet, null, 'old session has no wallet after rotation');
  eq(oldStatus.json?.player?.txCredits, 0, 'old session has no credits after rotation');
  eq(oldStatus.json?.player?.canPlay, false, 'old session cannot free-play (IP already claimed)');

  // Recovered session plays with paid credits: boot + step(frames) + step(signBurst).
  setMainScript([
    (s) => writeTetrisState(s, { score: [0x00, 0x00, 0x00], lines: [0x00, 0x00], level: 0x00, hramC0: 0x00, ffe1: 0x01 }),
  ]);
  const paidBoot = await call(bootPost, makeCtx(mainEnv, {
    method: 'POST', path: '/api/boot', token: TOKEN_C, ip: IP_C, body: { cartId: 'tetris' },
  }));
  eq(paidBoot.status, 200, 'paid boot -> 200');
  eq(paidBoot.json?.slotPubkey, SLOT0, 'paid boot reuses own slot0');
  eq(paidBoot.json?.player?.txCredits, 3868, 'paid boot consumes 1 credit -> 3,868');
  eq(paidBoot.json?.player?.freeState, 2, 'paid boot leaves freeState=2');
  eq(paidBoot.json?.player?.freeTxsLeft, 0, 'paid boot leaves freeTxsLeft=0');

  const paidStep = await call(stepPost, makeCtx(mainEnv, {
    method: 'POST', path: '/api/step', token: TOKEN_C, ip: IP_C,
    body: { slotPubkey: SLOT0, frames: [{ joypadMask: 0x10, maxInsns: 25000, renderPpu: 1 }] },
  }));
  eq(paidStep.status, 200, 'paid step -> 200');
  eq(paidStep.json?.player?.txCredits, 3867, 'paid step consumes 1 credit -> 3,867');

  const frameBeforeBurst = parseStateAccount(fromBase64(paidStep.json?.stateBase64 || '')).frameCount;
  const burst = await call(stepPost, makeCtx(mainEnv, {
    method: 'POST', path: '/api/step', token: TOKEN_C, ip: IP_C,
    body: { slotPubkey: SLOT0, signBurst: [{ ix0Insns: 17000, ix1Insns: 17000 }, { ix0Insns: 16500, ix1Insns: 16000 }] },
  }));
  eq(burst.status, 200, 'signBurst -> 200');
  eq(burst.json?.ok, true, 'signBurst ok=true');
  eq(burst.json?.signatures?.length, 2, 'signBurst returns 2 signatures');
  for (const sig of burst.json?.signatures || []) {
    check(typeof sig === 'string' && b58decode(sig).length === 64, 'burst signature is 64-byte base58');
  }
  eq(burst.json?.player?.txCredits, 3865, 'signBurst consumes 2 credits -> 3,865');
  const burstState = parseStateAccount(fromBase64(burst.json?.stateBase64 || ''));
  eq(burstState.frameCount, frameBeforeBurst + 4, 'burst advanced 4 frames (2 txs x 2 StepFrame)');
  eq(burstState.romPubkey, TETRIS_ROM_PUBKEY, 'burst state pins TETRIS_ROM_PUBKEY');

  const burstTxs = mainMock.sentTxs.slice(-2);
  eq(burstTxs.length, 2, '2 burst txs recorded');
  for (const [idx, tx] of burstTxs.entries()) {
    const sp = idx === 0 ? { ix0: 17000, ix1: 17000 } : { ix0: 16500, ix1: 16000 };
    eq(tx.instructions.length, 3, `burst tx ${idx} has 3 instructions`);
    eq(readU32LE(tx.instructions[0].data, 1), 1_400_000, `burst tx ${idx} cuLimit=1,400,000`);
    deepEq([...tx.instructions[1].data], [2, 0, sp.ix0 & 0xff, (sp.ix0 >> 8) & 0xff, 0], `burst tx ${idx} ix0 StepFrame data`);
    deepEq([...tx.instructions[2].data], [2, 0, sp.ix1 & 0xff, (sp.ix1 >> 8) & 0xff, 0], `burst tx ${idx} ix1 StepFrame data`);
    deepEq(tx.instructions[1].keys.map((k) => k.pubkey), [TETRIS_ROM_PUBKEY, SLOT0, sponsorKp.pubkey], `burst tx ${idx} ix0 3 accounts`);
    deepEq(tx.instructions[2].keys.map((k) => k.pubkey), [TETRIS_ROM_PUBKEY, SLOT0, sponsorKp.pubkey], `burst tx ${idx} ix1 3 accounts`);
    eq(tx.header.numRequiredSignatures, 1, `burst tx ${idx} has 1 signer`);
  }
  const burstSendCalls = mainMock.sendCalls.slice(-2);
  eq(burstSendCalls[0].opts.skipPreflight, true, 'burst tx 0 sent with skipPreflight=true');
  eq(burstSendCalls[1].opts.skipPreflight, true, 'burst tx 1 sent with skipPreflight=true');
  eq(burstTxs[0].recentBlockhash, burstTxs[1].recentBlockhash, 'burst txs share one recent blockhash');

  // Remainder carry across deposits + v0 loadedAddresses + object accountKeys normalization.
  const dep3 = await mainMock.addDeposit(senderA, 1_234_567, { blockTime: now, variant: 'objects', label: 'deposit-3' });
  const top3 = await call(checkTopupPost, makeCtx(mainEnv, { method: 'POST', path: '/api/check-topup', token: TOKEN_C, body: {} }));
  eq(top3.json?.newlyCreditedTxs, 247, 'remainder carry: (2000 + 1,234,567) / 5000 = 247 credits');
  eq(top3.json?.newlyCreditedLamports, 1_234_567, 'deposit-3 lamports credited');
  deepEq(top3.json?.matchedSigs, [dep3.signature], 'object-format accountKeys deposit matched');
  eq(top3.json?.player?.txCredits, 3865 + 247, 'txCredits=4,112 after deposit-3');
  eq(dbPlayer(mainSqlite, TOKEN_C).lamports_remainder, 1567, 'remainder=1,567 after deposit-3');

  const dep4 = await mainMock.addDeposit(senderA, 3000, { blockTime: now, variant: 'loaded', label: 'deposit-4' });
  const top4 = await call(checkTopupPost, makeCtx(mainEnv, { method: 'POST', path: '/api/check-topup', token: TOKEN_C, body: {} }));
  eq(top4.json?.newlyCreditedTxs, 0, 'deposit-4 adds 0 credits (1,567 + 3,000 = 4,567)');
  eq(top4.json?.newlyCreditedLamports, 3000, 'deposit-4 lamports counted');
  deepEq(top4.json?.matchedSigs, [dep4.signature], 'v0 loadedAddresses deposit matched');
  eq(dbPlayer(mainSqlite, TOKEN_C).lamports_remainder, 4567, 'remainder=4,567 after deposit-4');
  eq(top4.json?.player?.txCredits, 4112, 'txCredits still 4,112 after deposit-4');

  const dep5 = await mainMock.addDeposit(senderA, 433, { blockTime: now, variant: 'strings', label: 'deposit-5' });
  const top5 = await call(checkTopupPost, makeCtx(mainEnv, { method: 'POST', path: '/api/check-topup', token: TOKEN_C, body: {} }));
  eq(top5.json?.newlyCreditedTxs, 1, 'deposit-5 completes 5,000 lamports -> 1 credit');
  deepEq(top5.json?.matchedSigs, [dep5.signature], 'deposit-5 matched');
  eq(top5.json?.player?.txCredits, 4113, 'txCredits=4,113 after deposit-5');
  eq(dbPlayer(mainSqlite, TOKEN_C).lamports_remainder, 0, 'remainder=0 after deposit-5');
  eq(top5.json?.player?.lamportsDeposited, 19_347_000 + 1_234_567 + 3000 + 433, 'lamportsDeposited sums all credited deposits');

  // Step validation: every invalid request is 400/409 and never touches credits.
  const creditsBeforeInvalid = dbPlayer(mainSqlite, TOKEN_C).tx_credits;
  const invalidSteps = [
    ['empty frames', { slotPubkey: SLOT0, frames: [] }, 400],
    ['17 frames', { slotPubkey: SLOT0, frames: Array.from({ length: 17 }, () => ({ maxInsns: 1000 })) }, 400],
    ['maxInsns 0', { slotPubkey: SLOT0, frames: [{ maxInsns: 0 }] }, 400],
    ['maxInsns 65536', { slotPubkey: SLOT0, frames: [{ maxInsns: 65536 }] }, 400],
    ['joypadMask 256', { slotPubkey: SLOT0, frames: [{ joypadMask: 256, maxInsns: 1000 }] }, 400],
    ['renderPpu 2', { slotPubkey: SLOT0, frames: [{ maxInsns: 1000, renderPpu: 2 }] }, 400],
    ['cuLimit 49999', { slotPubkey: SLOT0, frames: [{ maxInsns: 1000 }], cuLimit: 49_999 }, 400],
    ['cuLimit 1400001', { slotPubkey: SLOT0, frames: [{ maxInsns: 1000 }], cuLimit: 1_400_001 }, 400],
    ['empty signBurst', { slotPubkey: SLOT0, signBurst: [] }, 400],
    ['9 signBurst', { slotPubkey: SLOT0, signBurst: Array.from({ length: 9 }, () => ({ ix0Insns: 1000, ix1Insns: 1000 })) }, 400],
    ['ix0Insns 0', { slotPubkey: SLOT0, signBurst: [{ ix0Insns: 0, ix1Insns: 1000 }] }, 400],
    ['ix1Insns 65536', { slotPubkey: SLOT0, signBurst: [{ ix0Insns: 1000, ix1Insns: 65536 }] }, 400],
    ['both modes', { slotPubkey: SLOT0, frames: [{ maxInsns: 1000 }], signBurst: [{ ix0Insns: 1000, ix1Insns: 1000 }] }, 400],
    ['neither mode', { slotPubkey: SLOT0 }, 400],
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

  // Expired lease is rejected until the owner boots again.
  mainSqlite.prepare('UPDATE pool_slots SET lease_expires_at = 1 WHERE slot_id = 0').run();
  const expiredStep = await call(stepPost, makeCtx(mainEnv, {
    method: 'POST', path: '/api/step', token: TOKEN_C, ip: IP_C,
    body: { slotPubkey: SLOT0, frames: [{ maxInsns: 1000 }] },
  }));
  eq(expiredStep.status, 409, 'step after lease expiry -> 409');
  setMainScript([(s) => writeTetrisState(s, { score: [0, 0, 0], lines: [0, 0], level: 0, hramC0: 0, ffe1: 1 })]);
  const reboot = await call(bootPost, makeCtx(mainEnv, {
    method: 'POST', path: '/api/boot', token: TOKEN_C, ip: IP_C, body: { cartId: 'tetris' },
  }));
  eq(reboot.status, 200, 'reboot after lease expiry -> 200');
  eq(reboot.json?.player?.txCredits, 4112, 'reboot consumes 1 credit -> 4,112');

  // RPC failure during boot refunds the credit and releases the slot.
  mainMock.failNextSend = { code: -32002, message: 'Transaction simulation failed: Error processing Instruction 1' };
  const failedBoot = await call(bootPost, makeCtx(mainEnv, {
    method: 'POST', path: '/api/boot', token: TOKEN_C, ip: IP_C, body: { cartId: 'tetris' },
  }));
  eq(failedBoot.status, 502, 'RPC failure during boot -> 502');
  eq(failedBoot.json?.ok, false, 'failed boot ok=false');
  eq(dbPlayer(mainSqlite, TOKEN_C).tx_credits, 4112, 'failed boot refunds credit');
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
  const slotB = bootB.json?.slotPubkey;
  const stepB = await call(stepPost, makeCtx(mainEnv, {
    method: 'POST', path: '/api/step', token: TOKEN_B, ip: IP_B,
    body: { slotPubkey: slotB, frames: [{ joypadMask: 0, maxInsns: 25000, renderPpu: 1 }, { joypadMask: 0, maxInsns: 25000, renderPpu: 1 }] },
  }));
  eq(stepB.status, 200, 'B multi-frame step -> 200');
  deepEq(stepB.json?.tetris, { score: 20000, lines: 30, level: 3, gameOver: false, freeRunJustEnded: false }, 'B tetris metrics 20,000/30/3');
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
});

// ===========================================================================
// 7. Pool exhaustion, lease recycling, free-tx ceiling (fresh env)
// ===========================================================================
await section('7. pool exhaustion + lease recycling + free ceiling', async () => {
  const E = freshEnv({ poolSize: 6 });
  E.mock.onStep = () => {};
  const tokens = Array.from({ length: 7 }, (_, i) => `${String(i + 1).padStart(2, '0')}${'f'.repeat(62)}`);

  const booted = [];
  for (let i = 0; i < 6; i++) {
    const r = await call(bootPost, makeCtx(E.env, {
      method: 'POST', path: '/api/boot', token: tokens[i], ip: `198.51.100.${i + 1}`, body: { cartId: 'tetris' },
    }));
    eq(r.status, 200, `pool fill boot ${i} -> 200`);
    eq(r.json?.slotPubkey, slotPubkeyFor(i), `pool fill boot ${i} claims slot ${i}`);
    eq(r.json?.player?.freeState, 1, `pool fill boot ${i} freeState=1`);
    booted.push(r);
  }

  const st0 = await call(statusGet, makeCtx(E.env, { path: '/api/status', token: tokens[0], ip: '198.51.100.1' }));
  eq(st0.json?.poolTotal, 6, 'poolTotal=6');
  eq(st0.json?.poolAvailable, 0, 'poolAvailable=0 when all 6 leased');
  eq(st0.json?.player?.activeSlotPubkey, slotPubkeyFor(0), 'token0 activeSlotPubkey=slot0');

  const busy = await call(bootPost, makeCtx(E.env, {
    method: 'POST', path: '/api/boot', token: tokens[6], ip: '198.51.100.7', body: { cartId: 'tetris' },
  }));
  eq(busy.status, 503, 'boot with full pool -> 503');
  eq(busy.json?.ok, false, 'POOL_BUSY ok=false');
  eq(busy.json?.code, 'POOL_BUSY', 'POOL_BUSY code');
  eq(busy.json?.error, POOL_BUSY_ERROR, 'POOL_BUSY exact message');
  const busyRow = dbPlayer(E.sqlite, tokens[6]);
  eq(busyRow.free_state, 0, 'POOL_BUSY does not consume freeState');
  eq(busyRow.free_txs_used, 0, 'POOL_BUSY does not consume free txs');
  eq(E.sqlite.prepare('SELECT COUNT(*) AS n FROM ip_free_claims').get().n, 6, 'POOL_BUSY does not claim IP');
  eq(E.sqlite.prepare('SELECT COUNT(*) AS n FROM ip_free_claims WHERE ip_hash = ?').get(sha256Hex('198.51.100.7' + 'test-salt')).n, 0, 'IP 7 unclaimed after POOL_BUSY');

  // Expire slot 2 -> next boot recycles it.
  E.sqlite.prepare('UPDATE pool_slots SET lease_expires_at = 1 WHERE slot_id = 2').run();
  const recycle = await call(bootPost, makeCtx(E.env, {
    method: 'POST', path: '/api/boot', token: tokens[6], ip: '198.51.100.7', body: { cartId: 'tetris' },
  }));
  eq(recycle.status, 200, 'boot after expiry recycles slot -> 200');
  eq(recycle.json?.slotPubkey, slotPubkeyFor(2), 'recycled expired slot 2');
  eq(recycle.json?.player?.freeState, 1, 'recycled boot starts free run');
  const oldOwnerStep = await call(stepPost, makeCtx(E.env, {
    method: 'POST', path: '/api/step', token: tokens[2], ip: '198.51.100.3',
    body: { slotPubkey: slotPubkeyFor(2), frames: [{ maxInsns: 1000 }] },
  }));
  eq(oldOwnerStep.status, 409, 'previous owner step on recycled slot -> 409');

  // Booting again reuses the caller's own slot and burns the next free tx.
  const reuse = await call(bootPost, makeCtx(E.env, {
    method: 'POST', path: '/api/boot', token: tokens[0], ip: '198.51.100.1', body: { cartId: 'v2_pq' },
  }));
  eq(reuse.status, 200, 'repeat boot reuses own slot -> 200');
  eq(reuse.json?.slotPubkey, slotPubkeyFor(0), 'repeat boot reuses slot 0');
  eq(reuse.json?.player?.freeTxsLeft, 178, 'repeat boot burns second free tx -> 178 left');
  eq(dbSlot(E.sqlite, 0).cart_id, 'v2_pq', 'reused slot updated cart_id');
  // Signer cart step (non-tetris) returns tetris=null and does not touch leaderboard.
  const signerStep = await call(stepPost, makeCtx(E.env, {
    method: 'POST', path: '/api/step', token: tokens[0], ip: '198.51.100.1',
    body: { slotPubkey: slotPubkeyFor(0), frames: [{ joypadMask: 0, maxInsns: 5000, renderPpu: 1 }] },
  }));
  eq(signerStep.status, 200, 'signer cart step -> 200');
  eq(signerStep.json?.tetris, null, 'signer cart step tetris=null');
  eq(signerStep.json?.player?.freeTxsLeft, 177, 'signer step burns third free tx -> 177 left');
  const lbSigner = await call(leaderboardGet, makeCtx(E.env, { path: '/api/leaderboard' }));
  deepEq(lbSigner.json?.entries, [], 'signer cart steps never enter leaderboard');

  // Free tx ceiling: 179 used -> boot uses #180 -> next boot is 402 and freeState=2.
  const hash0 = sha256Hex(tokens[0]);
  E.sqlite.prepare('UPDATE players SET free_txs_used = 179 WHERE token_hash = ?').run(hash0);
  const lastFree = await call(bootPost, makeCtx(E.env, {
    method: 'POST', path: '/api/boot', token: tokens[0], ip: '198.51.100.1', body: { cartId: 'tetris' },
  }));
  eq(lastFree.status, 200, 'boot at free_txs_used=179 -> 200 (tx #180)');
  eq(dbPlayer(E.sqlite, tokens[0]).free_txs_used, 180, 'free_txs_used=180');
  const overFree = await call(bootPost, makeCtx(E.env, {
    method: 'POST', path: '/api/boot', token: tokens[0], ip: '198.51.100.1', body: { cartId: 'tetris' },
  }));
  eq(overFree.status, 402, 'boot beyond 180 free txs -> 402');
  eq(overFree.json?.code, 'NEED_TOPUP', 'free ceiling code=NEED_TOPUP');
  eq(overFree.json?.error, FREE_ATTEMPT_OVER_ERROR, 'free ceiling exact message');
  eq(dbPlayer(E.sqlite, tokens[0]).free_state, 2, 'free ceiling sets free_state=2');

  // Step free-tx accounting and ceiling.
  const hash1 = sha256Hex(tokens[1]);
  const step1 = await call(stepPost, makeCtx(E.env, {
    method: 'POST', path: '/api/step', token: tokens[1], ip: '198.51.100.2',
    body: { slotPubkey: slotPubkeyFor(1), frames: [{ maxInsns: 1000 }] },
  }));
  eq(step1.status, 200, 'free step 1 tx -> 200');
  eq(dbPlayer(E.sqlite, tokens[1]).free_txs_used, 2, 'free_txs_used=2 after 1 boot + 1 step');
  const burst3 = await call(stepPost, makeCtx(E.env, {
    method: 'POST', path: '/api/step', token: tokens[1], ip: '198.51.100.2',
    body: { slotPubkey: slotPubkeyFor(1), signBurst: [{ ix0Insns: 1000, ix1Insns: 1000 }, { ix0Insns: 1000, ix1Insns: 1000 }, { ix0Insns: 1000, ix1Insns: 1000 }] },
  }));
  eq(burst3.status, 200, 'free signBurst 3 txs -> 200');
  eq(burst3.json?.signatures?.length, 3, 'free signBurst returns 3 signatures');
  eq(dbPlayer(E.sqlite, tokens[1]).free_txs_used, 5, 'free_txs_used=5 after 3-tx burst');
  eq(burst3.json?.player?.freeTxsLeft, 175, 'freeTxsLeft=175');

  E.sqlite.prepare('UPDATE players SET free_txs_used = 179 WHERE token_hash = ?').run(hash1);
  const burstOver = await call(stepPost, makeCtx(E.env, {
    method: 'POST', path: '/api/step', token: tokens[1], ip: '198.51.100.2',
    body: { slotPubkey: slotPubkeyFor(1), signBurst: [{ ix0Insns: 1000, ix1Insns: 1000 }, { ix0Insns: 1000, ix1Insns: 1000 }] },
  }));
  eq(burstOver.status, 402, 'signBurst exceeding free ceiling -> 402');
  eq(burstOver.json?.code, 'NEED_TOPUP', 'free burst ceiling code=NEED_TOPUP');
  eq(dbPlayer(E.sqlite, tokens[1]).free_txs_used, 179, 'failed free burst does not consume free txs');
  const oneMore = await call(stepPost, makeCtx(E.env, {
    method: 'POST', path: '/api/step', token: tokens[1], ip: '198.51.100.2',
    body: { slotPubkey: slotPubkeyFor(1), frames: [{ maxInsns: 1000 }] },
  }));
  eq(oneMore.status, 200, '1-tx step fits remaining free tx (#180) -> 200');
  eq(dbPlayer(E.sqlite, tokens[1]).free_txs_used, 180, 'free_txs_used=180');
  const noneLeft = await call(stepPost, makeCtx(E.env, {
    method: 'POST', path: '/api/step', token: tokens[1], ip: '198.51.100.2',
    body: { slotPubkey: slotPubkeyFor(1), frames: [{ maxInsns: 1000 }] },
  }));
  eq(noneLeft.status, 402, 'step with 0 free txs left -> 402');
  eq(noneLeft.json?.code, 'NEED_TOPUP', 'step 0 left code=NEED_TOPUP');
  eq(dbPlayer(E.sqlite, tokens[1]).free_state, 2, 'exhausted free run step sets free_state=2');

  // Failed boot during a fresh free run refunds the free tx and releases the slot.
  const E2 = freshEnv({ poolSize: 2 });
  E2.mock.onStep = () => {};
  E2.mock.failNextSend = { code: -32002, message: 'Transaction simulation failed: Error processing Instruction 1' };
  const failFree = await call(bootPost, makeCtx(E2.env, {
    method: 'POST', path: '/api/boot', token: tokens[0], ip: '198.51.100.1', body: { cartId: 'tetris' },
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
  eq(retryFree.json?.player?.freeTxsLeft, 179, 'retry free boot burns exactly 1 tx');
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
    method: 'POST', path: '/api/boot', token: tokenF, ip: IP_C, body: { cartId: 'tetris' },
  }));
  eq(boot.status, 200, 'full-account boot -> 200');
  const bootBytes = fromBase64(boot.json?.stateBase64 || '');
  eq(bootBytes.length, STATE_SIZE, 'full boot stateBase64 decodes to 22,560 bytes');
  eq(F.mock.accounts.get(slot0)?.data.length, STATE_SIZE, 'on-chain slot0 account is 22,560 B full');
  const bootParsed = parseStateAccount(bootBytes);
  eq(bootParsed.compact, false, 'full parseStateAccount compact=false');
  eq(bootParsed.frameCount, 1, 'full boot StateAcct frameCount=1');
  eq(bootParsed.romPubkey, TETRIS_ROM_PUBKEY, 'full boot StateAcct romPubkey');

  const step = await call(stepPost, makeCtx(F.env, {
    method: 'POST', path: '/api/step', token: tokenF, ip: IP_C,
    body: { slotPubkey: slot0, frames: [{ joypadMask: 0x80, maxInsns: 25000, renderPpu: 1 }] },
  }));
  eq(step.status, 200, 'full-account step -> 200');
  deepEq(step.json?.tetris, { score: 12442, lines: 12, level: 3, gameOver: false, freeRunJustEnded: false }, 'full-account tetris metrics decoded from 22,560 B state');
  const stepBytes = fromBase64(step.json?.stateBase64 || '');
  eq(stepBytes.length, STATE_SIZE, 'full step stateBase64 decodes to 22,560 bytes');
  eq(parseStateAccount(stepBytes).frameCount, 2, 'full step StateAcct frameCount=2');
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
    method: 'POST', path: '/api/boot', token: TOKEN_A, body: { cartId: 'tetris' },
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
