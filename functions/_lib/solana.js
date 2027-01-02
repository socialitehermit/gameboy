/**
 * Zero-dependency Solana client for Cloudflare Pages Functions.
 *
 * Pure WebCrypto Ed25519 + Base58 + Solana legacy transaction compiler/signer +
 * JSON-RPC client + StateAcct / Tetris BCD parser. No npm runtime dependencies,
 * no Node built-ins: Pages compiles functions/ directly.
 */

export const DEFAULT_PROGRAM_ID = 'GameBoyCabB2d46jYHJtLF9njCQjzHFNd2KDZzEXBTwv';
export const DEFAULT_SIGNER_ROM_PUBKEY = '7Z2z8t2yrFxNrEB9kvrf1EJJRFT2LxpvDiMghsw7mmro';
export const DEFAULT_TETRIS_ROM_PUBKEY = '5kXQHvdejMopY7P84RjdgZo8VdDCNPxZmCN8EWRqa1bu';
export const DEFAULT_HOPPER_ROM_PUBKEY = '4tY8WZZ7uLVqmhoaddxEWnPevg6LmeNytHaA1kvqqDWa';
export const DEFAULT_RPC_URL = 'https://solana-rpc.publicnode.com';

/** 0.000005 SOL = 1 transaction credit; 0.01 SOL = 2,000 credits (never expires). */
export const LAMPORTS_PER_TX_CREDIT = 5000;
/** Generous ceiling for 1 free run (covers a full 7-frame/tx run plus the Game Over curtain). */
export const FREE_ATTEMPT_MAX_TXS = 360;

export const COMPUTE_BUDGET_ID = 'ComputeBudget111111111111111111111111111111';
export const SYSTEM_PROGRAM_ID = '11111111111111111111111111111111';

export const JITO_TIP_ACCOUNTS = Object.freeze([
  '96gYZGLnJYVFmbjzopPSU6QiEV5fGqZNyN9nmNhvrZU5',
  'HFqU5x63VTqvQss8hp11i4wVV8bD44PvwucfZ2bU7gRe',
  'Cw8CFyM9FkoMi7K7Crf6HNQqf4uEMzpKw6QNghXLvLkY',
  'ADaUMid9yfUytqMBgopwjb2DTLSokTSzL1zt6iGPaS49',
  'DfXygSm4jCyNCybVYYK6DwvWqjKee8pbDmJGcLWNDXjh',
  'ADuUkR4vqLUMWXxW9gh6D6L8pMSawimctcNZ5pGwDcEt',
  'DttWaMuVvTiduZRnguLF7jNxTgiMBZ1hyAumKUiL2KRL',
  '3AVi9Tg9Uo68tJfuvoKvqKNWKkC5wPdSSdeBnizKZ6jT',
]);

/** SHA-256 of the canonical StateAcct bytes at the Tetris Frame-265 title screen. */
export const TETRIS_TITLE_FRAME265_SHA256 = '60c71e98207de2a0b1ba9b5ed3a0279db92af9306cd7d318226a04728cb28721';

// StateAcct layout: full = 22,560 B, compact Zero-RLE = 8,192 B (header 0..128 +
// RLE of raw[128..16800]; framebuffer 16800..22560 omitted on-chain).
export const STATE_SIZE = 22560;
export const COMPACT_STATE_SIZE = 8192;
export const OFF_FB = 16800;
export const OFF_ROM_PUBKEY = 80; // 80..112 = pinned 32-byte RomAcct pubkey
export const OFF_AUTH_16 = 112; // 112..128 = 16-byte sponsor authority prefix
export const OFF_FRAME_COUNT = 48;
export const OFF_TOTAL_INSNS = 56;
export const OFF_LAST_INSNS = 72;
export const OFF_LAST_HALT_FF = 76;
export const OFF_INITIALIZED = 77;
export const OFF_WRAM = 8320;
export const OFF_HRAM = 16672;

// Verified Tetris RAM offsets inside StateAcct.
export const TETRIS_OFFSETS = Object.freeze({
  SCORE: OFF_WRAM + 0xa0, // 8,480: 3-byte little-endian BCD (0..999,999)
  LINES: OFF_HRAM + 0x1e, // 16,702: 2-byte little-endian BCD (0..9,999) unless hramC0 == 0x77
  LEVEL: OFF_HRAM + 0x29, // 16,713: BCD byte (0..20)
  HRAM_C0: OFF_HRAM + 0x40, // 16,736: 0x77 sentinel disables line decoding
  FFE1: OFF_HRAM + 0x61, // 16,769: 0x00 only during active gameplay; non-zero after game over
});

// Verified GrokBoy "Bit Hopper" RAM offsets inside StateAcct (WRAM 8,320..).
export const HOPPER_OFFSETS = Object.freeze({
  MAGIC0: OFF_WRAM + 0, // 8,320: 0x42 ('B')
  MAGIC1: OFF_WRAM + 1, // 8,321: 0x48 ('H')
  PHASE: OFF_WRAM + 2, // 8,322: 0 = title, 1 = active gameplay, 2 = Game Over
  SCORE: OFF_WRAM + 4, // 8,324: uint32 LE (clamped to 999,999)
  CHIPS: OFF_WRAM + 8, // 8,328: uint16 LE
  SPEED: OFF_WRAM + 10, // 8,330: speed level byte (min 1)
});

export const IX_INIT = 0x00;
export const IX_STEP_FRAME = 0x02;

// Active-high joypad masks (must match the sBPF StepFrame ABI).
export const BTN_RIGHT = 0x01;
export const BTN_LEFT = 0x02;
export const BTN_UP = 0x04;
export const BTN_DOWN = 0x08;
export const BTN_A = 0x10;
export const BTN_B = 0x20;
export const BTN_SELECT = 0x40;
export const BTN_START = 0x80;

export function resolveConfig(env = {}) {
  return {
    programId: env.PROGRAM_ID || DEFAULT_PROGRAM_ID,
    signerRomPubkey: env.SIGNER_ROM_PUBKEY || DEFAULT_SIGNER_ROM_PUBKEY,
    tetrisRomPubkey: env.TETRIS_ROM_PUBKEY || DEFAULT_TETRIS_ROM_PUBKEY,
    hopperRomPubkey: env.HOPPER_ROM_PUBKEY || DEFAULT_HOPPER_ROM_PUBKEY,
    rpcUrl: env.SOLANA_RPC_URL || DEFAULT_RPC_URL,
    jitoBundleUrls: String(env.JITO_BUNDLE_URL || '')
      .split(',')
      .map((s) => s.trim())
      .filter(Boolean),
  };
}

// ---------------------------------------------------------------------------
// Base58 / Base64 / binary helpers
// ---------------------------------------------------------------------------
const B58_ALPHABET = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz';
const B58_MAP = new Int16Array(128).fill(-1);
for (let i = 0; i < B58_ALPHABET.length; i++) B58_MAP[B58_ALPHABET.charCodeAt(i)] = i;

export function b58encode(bytes) {
  if (!bytes || !bytes.length) return '';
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
  let out = '';
  for (let i = 0; i < bytes.length && bytes[i] === 0; i++) out += '1';
  for (let i = digits.length - 1; i >= 0; i--) out += B58_ALPHABET[digits[i]];
  return out;
}

export function b58decode(str) {
  if (typeof str !== 'string') throw new Error('Base58 input must be a string');
  if (!str.length) return new Uint8Array(0);
  if (str.length > 128) throw new Error(`Base58 input too long (${str.length} chars)`);
  const bytes = [];
  for (let i = 0; i < str.length; i++) {
    const c = str.charCodeAt(i);
    const val = c < 128 ? B58_MAP[c] : -1;
    if (val < 0) throw new Error(`Invalid base58 character: ${str[i]}`);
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
  let zeros = 0;
  while (zeros < str.length && str[zeros] === '1') zeros++;
  const out = new Uint8Array(zeros + bytes.length);
  for (let i = 0; i < bytes.length; i++) out[zeros + i] = bytes[bytes.length - 1 - i];
  return out;
}

/** True iff `str` is the canonical Base58 encoding of exactly 32 bytes. */
export function isValidPubkey(str) {
  if (typeof str !== 'string' || str.length < 32 || str.length > 44) return false;
  try {
    const raw = b58decode(str);
    return raw.length === 32 && b58encode(raw) === str;
  } catch {
    return false;
  }
}

export function toBase64(bytes) {
  let bin = '';
  const chunk = 0x8000;
  for (let i = 0; i < bytes.length; i += chunk) {
    bin += String.fromCharCode(...bytes.subarray(i, i + chunk));
  }
  return btoa(bin);
}

export function fromBase64(b64) {
  if (typeof b64 !== 'string') throw new Error('Base64 input must be a string');
  const bin = atob(b64);
  const out = new Uint8Array(bin.length);
  for (let i = 0; i < bin.length; i++) out[i] = bin.charCodeAt(i);
  return out;
}

export function bytesToHex(bytes) {
  let out = '';
  for (let i = 0; i < bytes.length; i++) out += bytes[i].toString(16).padStart(2, '0');
  return out;
}

export function hexToBytes(hex) {
  if (typeof hex !== 'string' || hex.length % 2 !== 0 || !/^[0-9a-fA-F]*$/.test(hex)) {
    throw new Error('Invalid hex string');
  }
  const out = new Uint8Array(hex.length / 2);
  for (let i = 0; i < out.length; i++) out[i] = parseInt(hex.slice(i * 2, i * 2 + 2), 16);
  return out;
}

export function concatBytes(...parts) {
  let len = 0;
  for (const p of parts) len += p.length;
  const out = new Uint8Array(len);
  let o = 0;
  for (const p of parts) {
    out.set(p, o);
    o += p.length;
  }
  return out;
}

export function u16le(n) {
  return new Uint8Array([n & 0xff, (n >> 8) & 0xff]);
}

export function u32le(n) {
  const b = new Uint8Array(4);
  new DataView(b.buffer).setUint32(0, n >>> 0, true);
  return b;
}

export function u64le(n) {
  const b = new Uint8Array(8);
  new DataView(b.buffer).setBigUint64(0, BigInt(n), true);
  return b;
}

export function encodeShortVec(len) {
  const out = [];
  let rem = len >>> 0;
  while (true) {
    let elem = rem & 0x7f;
    rem >>>= 7;
    if (rem === 0) {
      out.push(elem);
      break;
    }
    out.push(elem | 0x80);
  }
  return new Uint8Array(out);
}

export function sleep(ms) {
  return new Promise((resolve) => setTimeout(resolve, ms));
}

// ---------------------------------------------------------------------------
// WebCrypto Ed25519 keypairs & verification
// ---------------------------------------------------------------------------
const ED25519_PKCS8_PREFIX = new Uint8Array([
  0x30, 0x2e, 0x02, 0x01, 0x00, 0x30, 0x05, 0x06,
  0x03, 0x2b, 0x65, 0x70, 0x04, 0x22, 0x04, 0x20,
]);

function jwkXToPubkeyBytes(xB64Url) {
  let b64 = xB64Url.replace(/-/g, '+').replace(/_/g, '/');
  while (b64.length % 4 !== 0) b64 += '=';
  return fromBase64(b64);
}

/**
 * Derive an Ed25519 signing keypair from a 32-byte seed.
 * When `pubBytes32` is supplied (Solana 64-byte secret layout: seed || pubkey),
 * the public key is taken from it and the seed is verified to match it.
 */
export async function keypairFromSeed(seed32, pubBytes32 = null) {
  if (!(seed32 instanceof Uint8Array) || seed32.length !== 32) {
    throw new Error('Ed25519 seed must be exactly 32 bytes');
  }
  const pkcs8 = new Uint8Array(ED25519_PKCS8_PREFIX.length + 32);
  pkcs8.set(ED25519_PKCS8_PREFIX, 0);
  pkcs8.set(seed32, ED25519_PKCS8_PREFIX.length);
  const privateKey = await crypto.subtle.importKey('pkcs8', pkcs8, { name: 'Ed25519' }, !pubBytes32, ['sign']);
  let pubBytes = pubBytes32;
  if (!pubBytes) {
    const jwk = await crypto.subtle.exportKey('jwk', privateKey);
    pubBytes = jwkXToPubkeyBytes(jwk.x);
  }
  if (!(pubBytes instanceof Uint8Array) || pubBytes.length !== 32) {
    throw new Error('Ed25519 public key must be exactly 32 bytes');
  }
  const pubCopy = new Uint8Array(pubBytes);
  const kp = { pubkey: b58encode(pubCopy), pubBytes: pubCopy, privateKey };
  // Self-check: proves the 32-byte seed matches the supplied public key half.
  const probe = new TextEncoder().encode('arcade-key-check');
  const sig = new Uint8Array(await crypto.subtle.sign('Ed25519', privateKey, probe));
  if (!(await verifyEd25519(pubCopy, probe, sig))) {
    throw new Error('Ed25519 secret key does not match its public key');
  }
  return kp;
}

/** Parse SPONSOR_SECRET_KEY: 64-byte JSON array ([...]) or hex (64 or 128 hex chars). */
export async function keypairFromSecret(secret) {
  if (typeof secret !== 'string' || !secret.trim()) throw new Error('SPONSOR_SECRET_KEY is empty');
  const raw = secret.trim();
  let seed;
  let pubBytes = null;
  if (raw.startsWith('[')) {
    let arr;
    try {
      arr = JSON.parse(raw);
    } catch {
      throw new Error('SPONSOR_SECRET_KEY JSON array is malformed');
    }
    if (!Array.isArray(arr) || (arr.length !== 32 && arr.length !== 64)) {
      throw new Error('SPONSOR_SECRET_KEY JSON array must contain 64 bytes (or a 32-byte seed)');
    }
    for (const n of arr) {
      if (!Number.isInteger(n) || n < 0 || n > 255) throw new Error('SPONSOR_SECRET_KEY JSON array must contain byte values 0..255');
    }
    const bytes = Uint8Array.from(arr);
    seed = bytes.subarray(0, 32);
    if (bytes.length === 64) pubBytes = bytes.subarray(32, 64);
  } else {
    const hex = raw.replace(/^0x/i, '');
    if (hex.length !== 64 && hex.length !== 128) {
      throw new Error('SPONSOR_SECRET_KEY hex must be 64 chars (seed) or 128 chars (seed || pubkey)');
    }
    const bytes = hexToBytes(hex);
    seed = bytes.subarray(0, 32);
    if (bytes.length === 64) pubBytes = bytes.subarray(32, 64);
  }
  return keypairFromSeed(seed, pubBytes);
}

const keypairCache = new Map();

/** Cached per-isolate sponsor keypair derivation (keyed by secret material). */
export async function loadSponsorKeypair(secret) {
  const cached = keypairCache.get(secret);
  if (cached) return cached;
  const kp = await keypairFromSecret(secret);
  if (keypairCache.size >= 8) keypairCache.clear();
  keypairCache.set(secret, kp);
  return kp;
}

export async function verifyEd25519(pubBytes, messageBytes, signatureBytes) {
  if (!(pubBytes instanceof Uint8Array) || pubBytes.length !== 32) return false;
  if (!(signatureBytes instanceof Uint8Array) || signatureBytes.length !== 64) return false;
  try {
    const key = await crypto.subtle.importKey('raw', pubBytes, { name: 'Ed25519' }, false, ['verify']);
    return await crypto.subtle.verify('Ed25519', key, signatureBytes, messageBytes);
  } catch {
    return false;
  }
}

// ---------------------------------------------------------------------------
// Solana instruction builders (3-account authority-locked ABI)
// ---------------------------------------------------------------------------
export function setComputeUnitLimitIx(units) {
  return {
    programId: COMPUTE_BUDGET_ID,
    keys: [],
    data: concatBytes(new Uint8Array([2]), u32le(units)),
  };
}

/** 3 accounts: [rom readonly, state writable, sponsor signer readonly]; data [0x00]. */
export function initIx(programId, romPubkey, statePubkey, sponsorPubkey) {
  return {
    programId,
    keys: [
      { pubkey: romPubkey, isSigner: false, isWritable: false },
      { pubkey: statePubkey, isSigner: false, isWritable: true },
      { pubkey: sponsorPubkey, isSigner: true, isWritable: false },
    ],
    data: new Uint8Array([IX_INIT]),
  };
}

/** 3 accounts: [rom readonly, state writable, sponsor signer readonly]; data [2, joy, insns lo, insns hi, ppu]. */
export function stepFrameIx(programId, romPubkey, statePubkey, joypadMask, maxInsns, renderPpu, sponsorPubkey) {
  return {
    programId,
    keys: [
      { pubkey: romPubkey, isSigner: false, isWritable: false },
      { pubkey: statePubkey, isSigner: false, isWritable: true },
      { pubkey: sponsorPubkey, isSigner: true, isWritable: false },
    ],
    data: new Uint8Array([
      IX_STEP_FRAME,
      joypadMask & 0xff,
      maxInsns & 0xff,
      (maxInsns >> 8) & 0xff,
      renderPpu & 0xff,
    ]),
  };
}

export function transferSolIx(fromPubkey, toPubkey, lamports) {
  return {
    programId: SYSTEM_PROGRAM_ID,
    keys: [
      { pubkey: fromPubkey, isSigner: true, isWritable: true },
      { pubkey: toPubkey, isSigner: false, isWritable: true },
    ],
    data: concatBytes(u32le(2), u64le(lamports)),
  };
}

// ---------------------------------------------------------------------------
// Solana legacy message compiler & signer
// ---------------------------------------------------------------------------
function comparePubkeyBytes(a, b) {
  for (let i = 0; i < 32; i++) {
    if (a[i] !== b[i]) return a[i] - b[i];
  }
  return 0;
}

export function compileLegacyMessage(feePayerPubkey, recentBlockhashB58, instructions) {
  const metaMap = new Map();
  const rawByPubkey = new Map();
  const rawOf = (pk) => {
    let raw = rawByPubkey.get(pk);
    if (!raw) {
      raw = b58decode(pk);
      if (raw.length !== 32) throw new Error(`Invalid pubkey length for ${pk}`);
      rawByPubkey.set(pk, raw);
    }
    return raw;
  };
  const touch = (pubkey, isSigner, isWritable) => {
    rawOf(pubkey);
    const cur = metaMap.get(pubkey);
    if (!cur) {
      metaMap.set(pubkey, { pubkey, isSigner: Boolean(isSigner), isWritable: Boolean(isWritable) });
    } else {
      cur.isSigner = cur.isSigner || Boolean(isSigner);
      cur.isWritable = cur.isWritable || Boolean(isWritable);
    }
  };

  touch(feePayerPubkey, true, true);
  for (const ix of instructions) {
    touch(ix.programId, false, false);
    for (const k of ix.keys) touch(k.pubkey, k.isSigner, k.isWritable);
  }

  const feePayerMeta = metaMap.get(feePayerPubkey);
  const others = [...metaMap.values()].filter((m) => m.pubkey !== feePayerPubkey);
  // Solana account ordering: signer-writable, signer-readonly, non-signer-writable, non-signer-readonly,
  // each bucket sorted by raw 32-byte pubkey ascending.
  const rank = (m) => (m.isSigner ? (m.isWritable ? 0 : 1) : (m.isWritable ? 2 : 3));
  others.sort((a, b) => rank(a) - rank(b) || comparePubkeyBytes(rawOf(a.pubkey), rawOf(b.pubkey)));

  const accounts = [feePayerMeta, ...others];
  const indexOf = new Map(accounts.map((a, idx) => [a.pubkey, idx]));

  let numRequiredSignatures = 0;
  let numReadonlySigned = 0;
  let numReadonlyUnsigned = 0;
  for (const a of accounts) {
    if (a.isSigner) {
      numRequiredSignatures++;
      if (!a.isWritable) numReadonlySigned++;
    } else if (!a.isWritable) {
      numReadonlyUnsigned++;
    }
  }

  const blockhash = b58decode(recentBlockhashB58);
  if (blockhash.length !== 32) {
    throw new Error(`Bad recent blockhash length (${blockhash.length} bytes; expected 32)`);
  }

  const parts = [
    new Uint8Array([numRequiredSignatures, numReadonlySigned, numReadonlyUnsigned]),
    encodeShortVec(accounts.length),
    ...accounts.map((a) => rawOf(a.pubkey)),
    blockhash,
    encodeShortVec(instructions.length),
  ];

  for (const ix of instructions) {
    parts.push(new Uint8Array([indexOf.get(ix.programId)]));
    parts.push(encodeShortVec(ix.keys.length));
    parts.push(new Uint8Array(ix.keys.map((k) => indexOf.get(k.pubkey))));
    parts.push(encodeShortVec(ix.data.length));
    parts.push(ix.data);
  }

  return {
    messageBytes: concatBytes(...parts),
    signerPubkeys: accounts.slice(0, numRequiredSignatures).map((a) => a.pubkey),
    accountKeys: accounts.map((a) => a.pubkey),
  };
}

/** Sign a legacy transaction. `feePayerKp` signs first; `extraSigners` sign in pubkey order. */
export async function signLegacyTx(feePayerKp, recentBlockhashB58, instructions, extraSigners = []) {
  const { messageBytes, signerPubkeys } = compileLegacyMessage(feePayerKp.pubkey, recentBlockhashB58, instructions);
  const kpMap = new Map([[feePayerKp.pubkey, feePayerKp]]);
  for (const kp of extraSigners) kpMap.set(kp.pubkey, kp);

  const sigParts = [encodeShortVec(signerPubkeys.length)];
  let firstSig = null;
  for (const pk of signerPubkeys) {
    const kp = kpMap.get(pk);
    if (!kp) throw new Error(`Missing signer keypair for ${pk}`);
    const sigBuf = new Uint8Array(await crypto.subtle.sign('Ed25519', kp.privateKey, messageBytes));
    if (!firstSig) firstSig = sigBuf;
    sigParts.push(sigBuf);
  }
  const wire = concatBytes(...sigParts, messageBytes);
  return {
    wire,
    b64: toBase64(wire),
    signature: b58encode(firstSig),
    messageBytes,
    signerPubkeys,
  };
}

// ---------------------------------------------------------------------------
// Solana JSON-RPC client
// ---------------------------------------------------------------------------
export class SolanaRpcError extends Error {
  constructor(message, code = null, data = null) {
    super(message);
    this.name = 'SolanaRpcError';
    this.rpcCode = code;
    this.rpcData = data;
  }
}

export class TxFailedError extends Error {
  constructor(signature, txErr) {
    super(`Transaction ${signature} failed on-chain: ${JSON.stringify(txErr)}`);
    this.name = 'TxFailedError';
    this.signature = signature;
    this.txErr = txErr;
  }
}

export class TxTimeoutError extends Error {
  constructor(signature) {
    super(`Timed out waiting for Solana confirmation of ${signature}`);
    this.name = 'TxTimeoutError';
    this.signature = signature;
  }
}

/**
 * True when a JSON-RPC request failure is transient enough to try the next RPC URL:
 * network/fetch errors, aborts/timeouts, HTTP 429/5xx, or rate-limit/unavailable RPC errors.
 * Deterministic errors (e.g. -32002 simulation failure, -32602 invalid params) return false.
 */
function isFailoverError(err) {
  if (err instanceof SolanaRpcError) {
    return err.rpcCode === 429
      || err.rpcCode === -32005
      || /rate limit|too many requests/i.test(err.message || '');
  }
  if (err && typeof err.httpStatus === 'number') return err.httpStatus === 429 || err.httpStatus >= 500;
  return true;
}

const blockhashCache = new Map();
let cuNonceSeed = null;
let cuNonceSeq = 0;

/** Per-isolate randomized + monotonic CU limit (baseCu - 1..32768) so multi-isolate cached-blockhash txs never collide. */
export function nextUniqueCuLimit(baseCu = 1_400_000) {
  if (cuNonceSeed === null) cuNonceSeed = crypto.getRandomValues(new Uint16Array(1))[0] & 0x7fff;
  cuNonceSeq = (cuNonceSeq + 1) & 0x7fff;
  const delta = ((cuNonceSeed + cuNonceSeq) & 0x7fff) + 1;
  return Math.max(50_000, baseCu - delta);
}

export class SolanaRpc {
  constructor(rpcUrl, { timeoutMs = 12000, maxRetries = 2 } = {}) {
    this.rpcUrls = String(rpcUrl || DEFAULT_RPC_URL)
      .split(',')
      .map((s) => s.trim())
      .filter(Boolean);
    if (this.rpcUrls.length === 0) this.rpcUrls = [DEFAULT_RPC_URL];
    this.rpcUrl = this.rpcUrls[0];
    this._id = 1;
    this.timeoutMs = timeoutMs;
    this.maxRetries = maxRetries;
    this.lastWinningUrl = null;
  }

  async call(method, params = [], { retries = this.maxRetries } = {}) {
    let lastErr;
    const urls = this.rpcUrls.length > 1 && this.lastWinningUrl && this.rpcUrls.includes(this.lastWinningUrl)
      ? [this.lastWinningUrl, ...this.rpcUrls.filter((u) => u !== this.lastWinningUrl)]
      : this.rpcUrls;
    for (let cycle = 0; cycle <= retries; cycle++) {
      for (const url of urls) {
        const controller = new AbortController();
        const timer = setTimeout(() => controller.abort(), this.timeoutMs);
        try {
          const res = await fetch(url, {
            method: 'POST',
            headers: { 'content-type': 'application/json' },
            body: JSON.stringify({ jsonrpc: '2.0', id: this._id++, method, params }),
            signal: controller.signal,
          });
          if (!res.ok) {
            const err = new Error(`Solana RPC HTTP ${res.status}`);
            err.httpStatus = res.status;
            throw err;
          }
          const json = await res.json();
          if (json.error) {
            const base = json.error.message || JSON.stringify(json.error);
            const detail = json.error.data?.err ? ` (${JSON.stringify(json.error.data.err)})` : '';
            throw new SolanaRpcError(`Solana RPC ${method}: ${base}${detail}`, json.error.code ?? null, json.error.data ?? null);
          }
          this.lastWinningUrl = url;
          return json.result;
        } catch (err) {
          lastErr = err;
          // Deterministic RPC errors (e.g. -32002 simulation failure) must surface immediately
          // so callers like the CU_OVERFLOW preflight fail fast instead of hammering every endpoint.
          if (!isFailoverError(err)) throw err;
        } finally {
          clearTimeout(timer);
        }
      }
      if (cycle < retries) await sleep(200 * (cycle + 1));
    }
    throw lastErr;
  }

  async getLatestBlockhash(commitment = 'confirmed') {
    const r = await this.call('getLatestBlockhash', [{ commitment }]);
    return r.value;
  }

  async getLatestBlockhashCached(commitment = 'confirmed', ttlMs = 10000) {
    const key = this.rpcUrls[0];
    const entry = blockhashCache.get(key);
    if (entry && Date.now() - entry.ts < ttlMs) return entry.value;
    const value = await this.getLatestBlockhash(commitment);
    if (!blockhashCache.has(key) && blockhashCache.size >= 16) {
      const oldest = blockhashCache.keys().next().value;
      if (oldest !== undefined) blockhashCache.delete(oldest);
    }
    blockhashCache.set(key, { value, ts: Date.now() });
    return value;
  }

  invalidateBlockhashCache() {
    blockhashCache.delete(this.rpcUrls[0]);
  }

  async getAccountInfo(pubkey, commitment = 'processed') {
    const r = await this.call('getAccountInfo', [pubkey, { encoding: 'base64', commitment }]);
    return r ? r.value : null;
  }

  async getSignaturesForAddress(pubkey, opts = {}) {
    const r = await this.call('getSignaturesForAddress', [pubkey, opts]);
    return Array.isArray(r) ? r : [];
  }

  async getTransaction(signature, opts = {}) {
    const options = {
      commitment: 'confirmed',
      encoding: 'json',
      maxSupportedTransactionVersion: 1,
      ...opts,
    };
    try {
      return await this.call('getTransaction', [signature, options]);
    } catch (err) {
      // Agave 4.5 `solana transfer` emits v1 txs; older RPCs reject v1 with -32602 invalid params.
      if (err instanceof SolanaRpcError && err.rpcCode === -32602 && options.maxSupportedTransactionVersion === 1) {
        return this.call('getTransaction', [signature, { ...options, maxSupportedTransactionVersion: 0 }]);
      }
      throw err;
    }
  }

  async sendTransaction(b64, opts = {}) {
    return this.call('sendTransaction', [b64, { encoding: 'base64', ...opts }]);
  }

  async getSignatureStatuses(signatures) {
    const r = await this.call('getSignatureStatuses', [signatures]);
    return r && Array.isArray(r.value) ? r.value : [];
  }

  async getBalance(pubkey, commitment = 'confirmed') {
    const r = await this.call('getBalance', [pubkey, { commitment }]);
    return r.value;
  }

  async getMinimumBalanceForRentExemption(space) {
    return this.call('getMinimumBalanceForRentExemption', [space]);
  }

  /**
   * Build, sign (fee payer = kp), send, and confirm one legacy transaction.
   * Rebroadcasts the identical signed bytes every 2s until confirmed or the timeout elapses.
   */
  async sendAndConfirm(kp, instructions, {
    cuLimit = null,
    commitment = 'processed',
    skipPreflight = false,
    preflightCommitment = null,
    timeoutMs = 25000,
    cacheBlockhash = false,
    uniqueCuNonce = false,
    pollMs = null,
  } = {}) {
    let bh = cacheBlockhash
      ? await this.getLatestBlockhashCached('confirmed')
      : await this.getLatestBlockhash('confirmed');
    const effCu = cuLimit ? (uniqueCuNonce ? nextUniqueCuLimit(cuLimit) : cuLimit) : null;
    const ixs = effCu ? [setComputeUnitLimitIx(effCu), ...instructions] : instructions;
    const sendOpts = {
      skipPreflight,
      preflightCommitment: preflightCommitment || commitment,
    };
    let signed = await signLegacyTx(kp, bh.blockhash, ixs);
    let sig;
    try {
      sig = await this.sendTransaction(signed.b64, sendOpts);
    } catch (err) {
      const msg = `${err && err.message ? err.message : err} ${JSON.stringify(err && err.rpcData ? err.rpcData : '')}`;
      if (!cacheBlockhash || !/BlockhashNotFound|Blockhash not found/i.test(msg)) throw err;
      this.invalidateBlockhashCache();
      bh = await this.getLatestBlockhashCached('confirmed');
      signed = await signLegacyTx(kp, bh.blockhash, ixs);
      sig = await this.sendTransaction(signed.b64, sendOpts);
    }
    const ok = commitment === 'processed'
      ? new Set(['processed', 'confirmed', 'finalized'])
      : new Set(['confirmed', 'finalized']);
    const effectivePollMs = pollMs ?? (commitment === 'processed' ? 60 : 400);
    const start = Date.now();
    let lastSend = start;
    while (Date.now() - start < timeoutMs) {
      const value = await this.getSignatureStatuses([sig]);
      const v = value[0];
      if (v) {
        if (v.err) throw new TxFailedError(sig, v.err);
        if (v.confirmationStatus && ok.has(v.confirmationStatus)) return sig || signed.signature;
      }
      if (Date.now() - lastSend >= 2000) {
        lastSend = Date.now();
        this.sendTransaction(signed.b64, { skipPreflight: true }).catch(() => {});
      }
      await sleep(effectivePollMs);
    }
    throw new TxTimeoutError(sig);
  }

  /** Poll `getSignatureStatuses` until every signature reaches `commitment` (or timeout). */
  async confirmSignatures(signatures, { commitment = 'processed', timeoutMs = 12000, pollMs = 80 } = {}) {
    const ok = commitment === 'processed'
      ? new Set(['processed', 'confirmed', 'finalized'])
      : new Set(['confirmed', 'finalized']);
    const start = Date.now();
    while (Date.now() - start < timeoutMs) {
      const value = await this.getSignatureStatuses(signatures);
      let allDone = true;
      for (let i = 0; i < signatures.length; i++) {
        const v = value[i];
        if (!v || !v.confirmationStatus || !ok.has(v.confirmationStatus)) {
          allDone = false;
          break;
        }
        if (v.err) throw new TxFailedError(signatures[i], v.err);
      }
      if (allDone) return;
      await sleep(pollMs);
    }
    throw new TxTimeoutError(signatures.join(','));
  }
}

/**
 * Submit a base64 legacy-tx bundle to Jito block engines in parallel (up to 3 URLs).
 * Returns true iff at least one endpoint returned HTTP 200 without a JSON-RPC error.
 */
export async function sendJitoBundle(jitoBundleUrls, b64Txs, { timeoutMs = 1500 } = {}) {
  const urls = (Array.isArray(jitoBundleUrls) ? jitoBundleUrls : []).slice(0, 3);
  if (urls.length === 0) return false;
  const payload = JSON.stringify({
    jsonrpc: '2.0',
    id: 1,
    method: 'sendBundle',
    params: [b64Txs, { encoding: 'base64' }],
  });
  const results = await Promise.allSettled(urls.map(async (url) => {
    const controller = new AbortController();
    const timer = setTimeout(() => controller.abort(), timeoutMs);
    try {
      const res = await fetch(url, {
        method: 'POST',
        headers: { 'content-type': 'application/json' },
        body: payload,
        signal: controller.signal,
      });
      if (res.status !== 200) return false;
      const json = await res.json();
      return !json.error;
    } finally {
      clearTimeout(timer);
    }
  }));
  return results.some((r) => r.status === 'fulfilled' && r.value === true);
}

// ---------------------------------------------------------------------------
// StateAcct & Tetris BCD parsers
// ---------------------------------------------------------------------------

/**
 * Unpack a full 22,560 B StateAcct or a compact 8,192..22,559 B Zero-RLE StateAcct
 * into a fresh 22,560 B Uint8Array (header 0..128 + RLE of raw[128..16800]; FB omitted).
 * The returned array carries `.wasCompact`.
 */
export function unpackStateBytes(input) {
  const bytes = input instanceof Uint8Array ? input : new Uint8Array(input);
  if (!bytes || bytes.length < COMPACT_STATE_SIZE) {
    throw new Error(`Invalid StateAcct length: ${bytes ? bytes.length : 0} (expected ${COMPACT_STATE_SIZE} or ${STATE_SIZE})`);
  }
  const out = new Uint8Array(STATE_SIZE);
  if (bytes.length >= STATE_SIZE) {
    out.set(bytes.subarray(0, STATE_SIZE), 0);
    out.wasCompact = false;
    return out;
  }
  out.set(bytes.subarray(0, 128), 0);
  let pos = 128;
  let dst = 128;
  while (pos < bytes.length && dst < OFF_FB) {
    const b = bytes[pos++];
    if (b !== 0) {
      out[dst++] = b;
    } else {
      if (pos >= bytes.length) throw new Error('Truncated compact StateAcct RLE');
      const run = bytes[pos++];
      if (run === 0) break;
      if (dst + run > OFF_FB) throw new Error('Compact StateAcct RLE overflow');
      dst += run;
    }
  }
  out.wasCompact = true;
  return out;
}

export function parseStateAccount(input) {
  const bytes = input instanceof Uint8Array ? input : new Uint8Array(input);
  if (!bytes || bytes.length < COMPACT_STATE_SIZE) {
    throw new Error(`Invalid StateAcct length: ${bytes ? bytes.length : 0} (expected ${COMPACT_STATE_SIZE} or ${STATE_SIZE})`);
  }
  const compact = bytes.length < STATE_SIZE;
  const raw = compact ? unpackStateBytes(bytes) : bytes;
  const dv = new DataView(raw.buffer, raw.byteOffset, raw.byteLength);
  const romPubkeyBytes = raw.subarray(OFF_ROM_PUBKEY, OFF_ROM_PUBKEY + 32);
  let romNonZero = false;
  for (let i = 0; i < 32; i++) {
    if (romPubkeyBytes[i] !== 0) {
      romNonZero = true;
      break;
    }
  }
  return {
    raw,
    compact,
    frameCount: Number(dv.getBigUint64(OFF_FRAME_COUNT, true)),
    totalInsns: Number(dv.getBigUint64(OFF_TOTAL_INSNS, true)),
    lastInsns: dv.getUint32(OFF_LAST_INSNS, true),
    haltFf: raw[OFF_LAST_HALT_FF],
    initialized: raw[OFF_INITIALIZED],
    romPubkeyBytes,
    romPubkey: romNonZero ? b58encode(romPubkeyBytes) : null,
  };
}

function decodeBcdByte(b) {
  const hi = (b >> 4) & 0x0f;
  const lo = b & 0x0f;
  if (hi > 9 || lo > 9) return null;
  return hi * 10 + lo;
}

/**
 * Decode the verified Tetris RAM fields from a 22,560 B StateAcct.
 * - score: 3-byte LE BCD at WRAM+0xA0..0xA2 (null if any nibble > 9)
 * - lines: 2-byte LE BCD at HRAM+0x1E..0x1F when HRAM+0x40 !== 0x77, else 0
 * - level: BCD byte at HRAM+0x29 when nibbles <= 9, else the raw byte
 * - ffe1: HRAM+0x61; 0x00 only during active gameplay, non-zero after game over
 */
export function parseTetrisMetrics(input) {
  const bytes = input instanceof Uint8Array ? input : new Uint8Array(input);
  if (!bytes || bytes.length < STATE_SIZE) {
    throw new Error(`Invalid StateAcct length: ${bytes ? bytes.length : 0} (expected ${STATE_SIZE})`);
  }
  const d0 = decodeBcdByte(bytes[TETRIS_OFFSETS.SCORE]);
  const d1 = decodeBcdByte(bytes[TETRIS_OFFSETS.SCORE + 1]);
  const d2 = decodeBcdByte(bytes[TETRIS_OFFSETS.SCORE + 2]);
  const score = d0 === null || d1 === null || d2 === null ? null : d2 * 10000 + d1 * 100 + d0;

  const hramC0 = bytes[TETRIS_OFFSETS.HRAM_C0];
  let lines = 0;
  if (hramC0 !== 0x77) {
    const l0 = decodeBcdByte(bytes[TETRIS_OFFSETS.LINES]);
    const l1 = decodeBcdByte(bytes[TETRIS_OFFSETS.LINES + 1]);
    lines = l0 === null || l1 === null ? 0 : l1 * 100 + l0;
  }

  const lvByte = bytes[TETRIS_OFFSETS.LEVEL];
  const lvHi = (lvByte >> 4) & 0x0f;
  const lvLo = lvByte & 0x0f;
  const level = lvHi <= 9 && lvLo <= 9 ? lvHi * 10 + lvLo : lvByte;

  const ffe1 = bytes[TETRIS_OFFSETS.FFE1];
  const inActiveGameplay = ffe1 === 0x00 && hramC0 !== 0x00;
  const isGameOverScreen = ffe1 === 0x04 || ffe1 === 0x05 || ffe1 === 0x15 || ffe1 === 0x16 || ffe1 === 0x22;
  return {
    score,
    lines,
    level,
    hramC0,
    ffe1,
    inActiveGameplay,
    isGameOverScreen,
  };
}

/**
 * Decode the verified "Bit Hopper" RAM fields from a 22,560 B StateAcct.
 * - Magic bytes WRAM+0..1 must be 0x42 0x48 ('BH'); otherwise returns a non-gameplay sentinel
 *   (score null, phase 0, not active, not game over).
 * - score: uint32 LE at WRAM+4, clamped to 999,999
 * - chips (also reported as `lines`): uint16 LE at WRAM+8
 * - level: speed byte at WRAM+10, minimum 1
 * - phase: WRAM+2: 0 title, 1 active gameplay, 2 Game Over
 */
export function parseHopperMetrics(input) {
  const bytes = input instanceof Uint8Array ? input : new Uint8Array(input);
  if (!bytes || bytes.length < STATE_SIZE) {
    throw new Error(`Invalid StateAcct length: ${bytes ? bytes.length : 0} (expected ${STATE_SIZE})`);
  }
  if (bytes[OFF_WRAM] !== 0x42 || bytes[OFF_WRAM + 1] !== 0x48) {
    return {
      score: null,
      lines: 0,
      chips: 0,
      level: 1,
      phase: 0,
      inActiveGameplay: false,
      isGameOverScreen: false,
    };
  }
  const dv = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  const phase = bytes[OFF_WRAM + 2];
  const rawScore = dv.getUint32(OFF_WRAM + 4, true);
  const score = rawScore <= 999999 ? rawScore : 999999;
  const chips = dv.getUint16(OFF_WRAM + 8, true);
  const level = Math.max(1, bytes[OFF_WRAM + 10] || 1);
  const inActiveGameplay = phase === 0x01;
  const isGameOverScreen = phase === 0x02;
  return {
    score,
    lines: chips,
    chips,
    level,
    phase,
    inActiveGameplay,
    isGameOverScreen,
  };
}
