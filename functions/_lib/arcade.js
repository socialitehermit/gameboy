/**
 * Shared business logic + D1 queries for the Chromatic sponsored Mainnet arcade.
 *
 * Flow: 1 free attempt per connection (180 tx ceiling) -> sender-wallet 1:1 SOL
 * top-up credits (5,000 lamports per tx, never expires) -> verified on-chain
 * Tetris public leaderboard.
 */

import {
  LAMPORTS_PER_TX_CREDIT,
  FREE_ATTEMPT_MAX_TXS,
  LEASE_TTL_SEC,
  STATE_SIZE,
  COMPACT_STATE_SIZE,
  OFF_ROM_PUBKEY,
  unpackStateBytes,
  SolanaRpc,
  TxTimeoutError,
  resolveConfig,
  isValidPubkey,
  b58decode,
  b58encode,
  fromBase64,
  bytesToHex,
  initIx,
  stepFrameIx,
  setComputeUnitLimitIx,
  signLegacyTx,
  parseTetrisMetrics,
  verifyEd25519,
  loadSponsorKeypair,
  sleep,
} from './solana.js';

/** Cartridge catalog: cartId -> ROM selector + Frame-0 boot joypad mask. */
export const CARTS = Object.freeze({
  v2_pq: { rom: 'signer', bootJoy: 0x00 },
  legacy_multi_danger: { rom: 'signer', bootJoy: 0x01 },
  v0_alt: { rom: 'signer', bootJoy: 0x02 },
  v1: { rom: 'signer', bootJoy: 0x04 },
  tetris: { rom: 'tetris', bootJoy: 0x00 },
});

export const WALLET_LINKED_ERROR =
  'This wallet is already linked to another browser session. Connect that wallet to sign and recover your credits, or use a different sending address.';
export const FREE_CLAIMED_IP_ERROR =
  'Free attempt already used on this connection. Top up Competes… to continue playing!';
export const FREE_ATTEMPT_OVER_ERROR =
  'Free attempt complete! Enter your sending wallet and top up Competes… to play forever.';
export const POOL_BUSY_ERROR =
  'All arcade cabinets are currently in active games — retry in a moment.';

const TOKEN_RE = /^[0-9a-zA-Z]{32,128}$/;
const RECOVERY_MAX_SKEW_SEC = 300;
const RECOVERY_MESSAGE_PREFIX = 'gameboy.hrmt.cc recover ';
const DEFAULT_IP_SALT = 'chromatic-arcade-v1';

// ---------------------------------------------------------------------------
// HTTP helpers
// ---------------------------------------------------------------------------
export class ApiError extends Error {
  constructor(status, message, { code = null, extra = null } = {}) {
    super(message);
    this.name = 'ApiError';
    this.status = status;
    this.code = code;
    this.extra = extra || {};
  }
}

export function jsonResponse(data, status = 200) {
  return new Response(JSON.stringify(data), {
    status,
    headers: {
      'content-type': 'application/json; charset=utf-8',
      'cache-control': 'no-store',
    },
  });
}

export function errorResponse(err) {
  if (err instanceof ApiError) {
    const body = { ok: false };
    if (err.code) body.code = err.code;
    body.error = err.message;
    Object.assign(body, err.extra);
    return jsonResponse(body, err.status);
  }
  console.error('arcade internal error:', err && err.stack ? err.stack : err);
  return jsonResponse({ ok: false, error: 'Internal arcade error.' }, 500);
}

/** Wrap a Pages Function handler: ApiError -> JSON, anything else -> 500 JSON. */
export async function handleApi(fn) {
  try {
    return await fn();
  } catch (err) {
    return errorResponse(err);
  }
}

async function readJsonBody(request) {
  let body;
  try {
    body = await request.json();
  } catch {
    throw new ApiError(400, 'Request body must be valid JSON.');
  }
  if (!body || typeof body !== 'object' || Array.isArray(body)) {
    throw new ApiError(400, 'Request body must be a JSON object.');
  }
  return body;
}

// ---------------------------------------------------------------------------
// Crypto / request identity helpers
// ---------------------------------------------------------------------------
export function nowSec() {
  return Math.floor(Date.now() / 1000);
}

export async function sha256Hex(input) {
  const data = typeof input === 'string' ? new TextEncoder().encode(input) : input;
  const digest = await crypto.subtle.digest('SHA-256', data);
  return bytesToHex(new Uint8Array(digest));
}

export function getBearerToken(request) {
  const header = request.headers.get('authorization');
  if (!header) return null;
  const match = /^Bearer\s+(\S+)$/i.exec(header.trim());
  if (!match) return null;
  const token = match[1];
  return TOKEN_RE.test(token) ? token : null;
}

export function getClientIp(request) {
  const cf = request.headers.get('cf-connecting-ip');
  if (cf && cf.trim()) return cf.trim();
  const xff = request.headers.get('x-forwarded-for');
  if (xff && xff.trim()) return xff.split(',')[0].trim();
  return 'unknown';
}

export async function getIpHash(env, request) {
  const salt = env.IP_HASH_SALT || DEFAULT_IP_SALT;
  return sha256Hex(getClientIp(request) + salt);
}

/** Strip control/format chars, collapse whitespace, trim, cap at 16 code points. */
export function sanitizeDisplayName(raw) {
  if (typeof raw !== 'string') return '';
  const cleaned = raw
    .replace(/[\u0000-\u0008\u000B\u000C\u000E-\u001F\u007F-\u009F\u200B-\u200F\u202A-\u202E\u2060-\u206F\uFEFF]/g, '')
    .replace(/\s+/g, ' ')
    .trim();
  return Array.from(cleaned).slice(0, 16).join('');
}

function shortWallet(wallet) {
  if (typeof wallet !== 'string' || !wallet) return null;
  if (wallet.length <= 10) return wallet;
  return `${wallet.slice(0, 4)}…${wallet.slice(-4)}`;
}

// ---------------------------------------------------------------------------
// Config / sponsor helpers
// ---------------------------------------------------------------------------
async function resolveSponsor(env, { requireSecret = false } = {}) {
  const secret = env.SPONSOR_SECRET_KEY;
  if (typeof secret === 'string' && secret.trim()) {
    try {
      const kp = await loadSponsorKeypair(secret);
      return { kp, pubkey: kp.pubkey };
    } catch (err) {
      console.error('Invalid SPONSOR_SECRET_KEY:', err && err.message ? err.message : err);
      throw new ApiError(503, 'Arcade sponsor key is not configured correctly.');
    }
  }
  if (!requireSecret && typeof env.SPONSOR_PUBKEY === 'string' && isValidPubkey(env.SPONSOR_PUBKEY)) {
    return { kp: null, pubkey: env.SPONSOR_PUBKEY };
  }
  throw new ApiError(503, 'Arcade is not configured: set the SPONSOR_SECRET_KEY secret.');
}

function requireArcadeConfig(env) {
  const config = resolveConfig(env);
  if (!isValidPubkey(config.programId) || !isValidPubkey(config.signerRomPubkey) || !isValidPubkey(config.tetrisRomPubkey)) {
    throw new ApiError(503, 'Arcade program configuration is invalid.');
  }
  return config;
}

function romForCart(config, cartId) {
  const cart = Object.prototype.hasOwnProperty.call(CARTS, cartId) ? CARTS[cartId] : null;
  if (!cart) return null;
  return {
    cart,
    romPubkey: cart.rom === 'tetris' ? config.tetrisRomPubkey : config.signerRomPubkey,
  };
}

// ---------------------------------------------------------------------------
// D1 helpers
// ---------------------------------------------------------------------------
function changesOf(result) {
  return result && result.meta && typeof result.meta.changes === 'number' ? result.meta.changes : 0;
}

function isUniqueViolation(err) {
  const msg = String(err && err.message ? err.message : err);
  if (/UNIQUE constraint failed/i.test(msg)) return true;
  return err && (err.errcode === 1555 || err.errcode === 2067 || err.code === 'SQLITE_CONSTRAINT_PRIMARYKEY' || err.code === 'SQLITE_CONSTRAINT_UNIQUE');
}

async function getPlayer(db, tokenHash) {
  return db.prepare('SELECT * FROM players WHERE token_hash = ?').bind(tokenHash).first();
}

async function authenticate(context, now) {
  const token = getBearerToken(context.request);
  if (!token) {
    throw new ApiError(401, 'Missing or invalid player token. Send Authorization: Bearer <32..128 alphanumeric token>.');
  }
  const tokenHash = await sha256Hex(token);
  let player = await getPlayer(context.env.DB, tokenHash);
  if (!player) {
    await context.env.DB
      .prepare('INSERT OR IGNORE INTO players (token_hash, created_at, updated_at) VALUES (?, ?, ?)')
      .bind(tokenHash, now, now)
      .run();
    player = await getPlayer(context.env.DB, tokenHash);
  }
  if (!player) throw new ApiError(500, 'Could not initialize player record.');
  return { tokenHash, player };
}

async function buildPlayerView(env, player, { ipHash = null, now }) {
  let ipClaimed = false;
  if (player.free_state === 0 && ipHash) {
    const claim = await env.DB.prepare('SELECT 1 AS ok FROM ip_free_claims WHERE ip_hash = ?').bind(ipHash).first();
    ipClaimed = Boolean(claim);
  }
  const activeSlot = await env.DB
    .prepare('SELECT state_pubkey FROM pool_slots WHERE leased_by = ? AND lease_expires_at >= ? ORDER BY slot_id ASC LIMIT 1')
    .bind(player.token_hash, now)
    .first();
  const freeTxsLeft = player.free_state === 0
    ? FREE_ATTEMPT_MAX_TXS
    : player.free_state === 1
      ? Math.max(0, FREE_ATTEMPT_MAX_TXS - player.free_txs_used)
      : 0;
  const canPlay = player.tx_credits > 0
    || player.free_state === 1
    || (player.free_state === 0 && !ipClaimed);
  return {
    senderWallet: player.sender_wallet ?? null,
    displayName: player.display_name ?? null,
    freeState: player.free_state,
    freeTxsLeft,
    txCredits: player.tx_credits,
    lamportsDeposited: player.lamports_deposited,
    bestScore: player.best_score,
    bestLines: player.best_lines,
    bestLevel: player.best_level,
    bestTxSig: player.best_tx_sig ?? null,
    canPlay,
    activeSlotPubkey: activeSlot ? activeSlot.state_pubkey : null,
  };
}

async function mapWithConcurrency(items, limit, fn) {
  const out = new Array(items.length);
  let next = 0;
  const workers = new Array(Math.min(limit, items.length)).fill(null).map(async () => {
    while (true) {
      const idx = next++;
      if (idx >= items.length) return;
      out[idx] = await fn(items[idx], idx);
    }
  });
  await Promise.all(workers);
  return out;
}

// ---------------------------------------------------------------------------
// GET /api/status
// ---------------------------------------------------------------------------
export async function apiStatus(context) {
  const { env } = context;
  const now = nowSec();
  const { player } = await authenticate(context, now);
  const sponsor = await resolveSponsor(env);
  const ipHash = await getIpHash(env, context.request);

  const totalRow = await env.DB.prepare('SELECT COUNT(*) AS n FROM pool_slots').first();
  const availRow = await env.DB
    .prepare('SELECT COUNT(*) AS n FROM pool_slots WHERE leased_by IS NULL OR lease_expires_at < ?')
    .bind(now)
    .first();

  return jsonResponse({
    ok: true,
    arcadeEnabled: true,
    sponsorPubkey: sponsor.pubkey,
    lamportsPerCredit: LAMPORTS_PER_TX_CREDIT,
    freeMaxTxs: FREE_ATTEMPT_MAX_TXS,
    poolTotal: Number(totalRow ? totalRow.n : 0),
    poolAvailable: Number(availRow ? availRow.n : 0),
    player: await buildPlayerView(env, player, { ipHash, now }),
  });
}

// ---------------------------------------------------------------------------
// POST /api/register-wallet
// ---------------------------------------------------------------------------
async function verifyRecoveryProof(body, senderWallet, now) {
  const sigB64 = body.recoverSignatureBase64;
  const ts = body.recoverTimestamp;
  if (typeof sigB64 !== 'string' || !sigB64) return false;
  if (typeof ts !== 'number' || !Number.isInteger(ts)) return false;
  if (Math.abs(now - ts) > RECOVERY_MAX_SKEW_SEC) return false;
  let sigBytes;
  try {
    sigBytes = fromBase64(sigB64);
  } catch {
    return false;
  }
  if (sigBytes.length !== 64) return false;
  let pubBytes;
  try {
    pubBytes = b58decode(senderWallet);
  } catch {
    return false;
  }
  if (pubBytes.length !== 32) return false;
  const message = new TextEncoder().encode(`${RECOVERY_MESSAGE_PREFIX}${senderWallet} ${ts}`);
  return verifyEd25519(pubBytes, message, sigBytes);
}

async function mergeRecoveredPlayer(env, { owner, callerTokenHash, senderWallet, displayName, now }) {
  const caller = await getPlayer(env.DB, callerTokenHash);
  const freeState = Math.max(owner.free_state, caller ? caller.free_state : 0);
  const freeTxsUsed = Math.max(owner.free_txs_used, caller ? caller.free_txs_used : 0);
  const bestSource = (caller && caller.best_score > owner.best_score) ? caller : owner;
  const totalRemainder = (owner.lamports_remainder || 0) + (caller ? caller.lamports_remainder || 0 : 0);
  const carryCredits = Math.floor(totalRemainder / LAMPORTS_PER_TX_CREDIT);
  const remainder = totalRemainder % LAMPORTS_PER_TX_CREDIT;
  const txCredits = (owner.tx_credits || 0) + (caller ? caller.tx_credits || 0 : 0) + carryCredits;
  const lamportsDeposited = (owner.lamports_deposited || 0) + (caller ? caller.lamports_deposited || 0 : 0);
  const finalName = displayName !== undefined
    ? displayName
    : (owner.display_name ?? (caller ? caller.display_name : null) ?? null);
  const createdAt = Math.min(owner.created_at, caller ? caller.created_at : owner.created_at);

  // Delete the old owner row first so the UNIQUE(sender_wallet) constraint is free,
  // then move the merged wallet state onto the caller's token_hash. D1 batch is atomic.
  await env.DB.batch([
    env.DB.prepare('DELETE FROM players WHERE token_hash = ?').bind(owner.token_hash),
    env.DB.prepare(
      `UPDATE players SET sender_wallet = ?, display_name = ?, wallet_registered_at = ?, free_state = ?,
         free_txs_used = ?, tx_credits = ?, lamports_deposited = ?, lamports_remainder = ?,
         best_score = ?, best_lines = ?, best_level = ?, best_tx_sig = ?, best_state_pubkey = ?,
         created_at = ?, updated_at = ?
       WHERE token_hash = ?`
    ).bind(
      senderWallet, finalName, owner.wallet_registered_at ?? now, freeState,
      freeTxsUsed, txCredits, lamportsDeposited, remainder,
      bestSource.best_score, bestSource.best_lines, bestSource.best_level,
      bestSource.best_tx_sig ?? null, bestSource.best_state_pubkey ?? null,
      createdAt, now, callerTokenHash,
    ),
    env.DB.prepare('UPDATE pool_slots SET leased_by = ? WHERE leased_by = ?').bind(callerTokenHash, owner.token_hash),
  ]);
}

export async function apiRegisterWallet(context) {
  const { env, request } = context;
  const now = nowSec();
  const { tokenHash, player } = await authenticate(context, now);
  const body = await readJsonBody(request);

  const senderWallet = typeof body.senderWallet === 'string' ? body.senderWallet.trim() : '';
  if (!isValidPubkey(senderWallet)) {
    throw new ApiError(400, 'senderWallet must be a valid Base58 Solana address.');
  }
  const sponsor = await resolveSponsor(env);
  if (senderWallet === sponsor.pubkey) {
    throw new ApiError(400, 'The sponsor wallet cannot be registered as a sending wallet.');
  }

  let displayName; // undefined = not provided
  if (body.displayName !== undefined && body.displayName !== null) {
    if (typeof body.displayName !== 'string') throw new ApiError(400, 'displayName must be a string.');
    displayName = sanitizeDisplayName(body.displayName);
    if (!displayName) throw new ApiError(400, 'displayName must contain 1..16 printable characters.');
  }

  const owner = await env.DB.prepare('SELECT * FROM players WHERE sender_wallet = ?').bind(senderWallet).first();
  if (!owner) {
    const sameWallet = player.sender_wallet === senderWallet;
    const registeredAt = sameWallet && player.wallet_registered_at ? player.wallet_registered_at : now;
    await env.DB.prepare(
      `UPDATE players SET sender_wallet = ?, wallet_registered_at = ?,
         display_name = COALESCE(?, display_name), updated_at = ?
       WHERE token_hash = ?`
    ).bind(senderWallet, registeredAt, displayName !== undefined ? displayName : null, now, tokenHash).run();
  } else if (owner.token_hash === tokenHash) {
    if (displayName !== undefined) {
      await env.DB.prepare('UPDATE players SET display_name = ?, updated_at = ? WHERE token_hash = ?')
        .bind(displayName, now, tokenHash).run();
    }
  } else {
    const recovered = await verifyRecoveryProof(body, senderWallet, now);
    if (!recovered) throw new ApiError(409, WALLET_LINKED_ERROR);
    await mergeRecoveredPlayer(env, { owner, callerTokenHash: tokenHash, senderWallet, displayName, now });
  }

  const fresh = await getPlayer(env.DB, tokenHash);
  const ipHash = await getIpHash(env, request);
  return jsonResponse({ ok: true, player: await buildPlayerView(env, fresh, { ipHash, now }) });
}

// ---------------------------------------------------------------------------
// POST /api/check-topup
// ---------------------------------------------------------------------------
function extractSponsorGain(tx, sponsorPubkey, senderWallet) {
  if (!tx || !tx.meta || tx.meta.err != null) return null;
  const pre = tx.meta.preBalances;
  const post = tx.meta.postBalances;
  if (!Array.isArray(pre) || !Array.isArray(post)) return null;
  const msgKeys = tx.transaction && tx.transaction.message ? tx.transaction.message.accountKeys : null;
  if (!Array.isArray(msgKeys)) return null;

  const keys = [];
  for (const k of msgKeys) {
    const pk = typeof k === 'string' ? k : (k && typeof k.pubkey === 'string' ? k.pubkey : null);
    if (pk) keys.push(pk);
  }
  const loaded = tx.meta.loadedAddresses;
  if (loaded) {
    if (Array.isArray(loaded.writable)) keys.push(...loaded.writable);
    if (Array.isArray(loaded.readonly)) keys.push(...loaded.readonly);
  }

  const sponsorIdx = keys.indexOf(sponsorPubkey);
  const senderIdx = keys.indexOf(senderWallet);
  if (sponsorIdx < 0 || senderIdx < 0) return null;
  if (sponsorIdx >= pre.length || sponsorIdx >= post.length || senderIdx >= pre.length || senderIdx >= post.length) return null;

  const sponsorGain = post[sponsorIdx] - pre[sponsorIdx];
  const senderSpent = pre[senderIdx] - post[senderIdx];
  if (!(sponsorGain > 0) || !(senderSpent > 0)) return null;
  return { sponsorGain, senderSpent };
}

// credits_added is derived from the player's pre-update remainder inside the same atomic batch.
const SQL_CREDIT_INSERT = `INSERT INTO credited_deposits (tx_sig, token_hash, sender_wallet, lamports, credits_added, credited_at)
  VALUES (?, ?, ?, CAST(? AS INTEGER),
    (SELECT CAST((lamports_remainder + CAST(? AS INTEGER)) / ${LAMPORTS_PER_TX_CREDIT} AS INTEGER) FROM players WHERE token_hash = ?),
    CAST(? AS INTEGER))`;
const SQL_CREDIT_UPDATE = `UPDATE players SET
  tx_credits = tx_credits + CAST((lamports_remainder + CAST(? AS INTEGER)) / ${LAMPORTS_PER_TX_CREDIT} AS INTEGER),
  lamports_remainder = (lamports_remainder + CAST(? AS INTEGER)) - CAST((lamports_remainder + CAST(? AS INTEGER)) / ${LAMPORTS_PER_TX_CREDIT} AS INTEGER) * ${LAMPORTS_PER_TX_CREDIT},
  lamports_deposited = lamports_deposited + CAST(? AS INTEGER),
  updated_at = CAST(? AS INTEGER)
WHERE token_hash = ?`;

export async function apiCheckTopup(context) {
  const { env, request } = context;
  const now = nowSec();
  const { tokenHash, player } = await authenticate(context, now);
  if (!player.sender_wallet) {
    throw new ApiError(400, 'Register your sending wallet before checking for top-ups.');
  }
  const config = requireArcadeConfig(env);
  const sponsor = await resolveSponsor(env, { requireSecret: true });
  const rpc = new SolanaRpc(config.rpcUrl);

  let sigInfos;
  try {
    sigInfos = await rpc.getSignaturesForAddress(sponsor.pubkey, { limit: 40 });
  } catch (err) {
    console.error('check-topup getSignaturesForAddress failed:', err && err.message ? err.message : err);
    throw new ApiError(502, 'Solana RPC unavailable while checking top-ups. Try again in a moment.');
  }

  // Successful signatures only (err must be null); process oldest-first so remainder carries chronologically.
  const candidates = sigInfos
    .filter((s) => s && typeof s.signature === 'string' && s.err == null)
    .reverse();

  let alreadyCredited = new Set();
  if (candidates.length) {
    const placeholders = candidates.map(() => '?').join(',');
    const rows = await env.DB
      .prepare(`SELECT tx_sig FROM credited_deposits WHERE tx_sig IN (${placeholders})`)
      .bind(...candidates.map((s) => s.signature))
      .all();
    alreadyCredited = new Set((rows.results || []).map((r) => r.tx_sig));
  }

  const minBlockTime = player.wallet_registered_at != null ? player.wallet_registered_at - 60 : null;
  const pending = candidates.filter((s) => {
    if (alreadyCredited.has(s.signature)) return false;
    if (minBlockTime != null && s.blockTime != null && s.blockTime < minBlockTime) return false;
    return true;
  });

  const fetched = await mapWithConcurrency(pending, 5, async (info) => {
    try {
      const tx = await rpc.getTransaction(info.signature, {
        commitment: 'confirmed',
        encoding: 'json',
        maxSupportedTransactionVersion: 0,
      });
      return { info, tx };
    } catch (err) {
      return { info, tx: null };
    }
  });

  let newlyCreditedLamports = 0;
  let newlyCreditedTxs = 0;
  const matchedSigs = [];

  for (const { info, tx } of fetched) {
    const gain = extractSponsorGain(tx, sponsor.pubkey, player.sender_wallet);
    if (!gain) continue;
    if (minBlockTime != null && tx.blockTime != null && tx.blockTime < minBlockTime) continue;

    try {
      await env.DB.batch([
        env.DB.prepare(SQL_CREDIT_INSERT).bind(
          info.signature, tokenHash, player.sender_wallet, gain.sponsorGain,
          gain.sponsorGain, tokenHash, now,
        ),
        env.DB.prepare(SQL_CREDIT_UPDATE).bind(
          gain.sponsorGain, gain.sponsorGain, gain.sponsorGain, gain.sponsorGain, now, tokenHash,
        ),
      ]);
    } catch (err) {
      if (isUniqueViolation(err)) continue; // concurrent check-topup already credited this deposit
      throw err;
    }

    const ledger = await env.DB
      .prepare('SELECT credits_added FROM credited_deposits WHERE tx_sig = ?')
      .bind(info.signature)
      .first();
    const creditsAdded = ledger ? Number(ledger.credits_added) : 0;
    newlyCreditedLamports += gain.sponsorGain;
    newlyCreditedTxs += creditsAdded;
    matchedSigs.push(info.signature);
  }

  const fresh = await getPlayer(env.DB, tokenHash);
  const ipHash = await getIpHash(env, request);
  return jsonResponse({
    ok: true,
    newlyCreditedLamports,
    newlyCreditedTxs,
    matchedSigs,
    player: await buildPlayerView(env, fresh, { ipHash, now }),
  });
}

// ---------------------------------------------------------------------------
// POST /api/boot
// ---------------------------------------------------------------------------
async function leaseSlot(db, tokenHash, cartId, now) {
  for (let attempt = 0; attempt < 3; attempt++) {
    const cand = await db.prepare(
      `SELECT slot_id, state_pubkey FROM pool_slots
       WHERE leased_by = ? OR lease_expires_at < ?
       ORDER BY CASE WHEN leased_by = ? THEN 0 ELSE 1 END, slot_id ASC
       LIMIT 1`
    ).bind(tokenHash, now, tokenHash).first();
    if (!cand) return null;
    const res = await db.prepare(
      `UPDATE pool_slots SET leased_by = ?, cart_id = ?, lease_expires_at = ?,
         in_game_seen = 0, run_best_score = 0, run_best_lines = 0, run_best_level = 0, last_tx_sig = NULL
       WHERE slot_id = ? AND (leased_by IS NULL OR leased_by = ? OR lease_expires_at < ?)`
    ).bind(tokenHash, cartId, now + LEASE_TTL_SEC, cand.slot_id, tokenHash, now).run();
    if (changesOf(res) > 0) return { slot_id: cand.slot_id, state_pubkey: cand.state_pubkey };
  }
  return null;
}

async function releaseSlot(db, slotId, tokenHash) {
  await db.prepare(
    `UPDATE pool_slots SET leased_by = NULL, cart_id = NULL, lease_expires_at = 0,
       in_game_seen = 0, run_best_score = 0, run_best_lines = 0, run_best_level = 0, last_tx_sig = NULL
     WHERE slot_id = ? AND leased_by = ?`
  ).bind(slotId, tokenHash).run();
}

/** Charge 1 boot tx: paid credit first, then active free run, then first-time IP-claimed free run. */
async function chargeBoot(db, tokenHash, ipHash, now) {
  let res = await db.prepare(
    'UPDATE players SET tx_credits = tx_credits - 1, updated_at = ? WHERE token_hash = ? AND tx_credits > 0'
  ).bind(now, tokenHash).run();
  if (changesOf(res) > 0) return { kind: 'credits', amount: 1 };

  res = await db.prepare(
    `UPDATE players SET free_txs_used = free_txs_used + 1, updated_at = ?
     WHERE token_hash = ? AND free_state = 1 AND free_txs_used < ?`
  ).bind(now, tokenHash, FREE_ATTEMPT_MAX_TXS).run();
  if (changesOf(res) > 0) return { kind: 'free', amount: 1 };

  const claim = await db.prepare('INSERT OR IGNORE INTO ip_free_claims (ip_hash, claimed_at) VALUES (?, ?)')
    .bind(ipHash, now).run();
  if (changesOf(claim) === 0) {
    await db.prepare('UPDATE players SET free_state = 2, updated_at = ? WHERE token_hash = ? AND free_state = 0')
      .bind(now, tokenHash).run();
    return null;
  }

  res = await db.prepare(
    'UPDATE players SET free_state = 1, free_txs_used = 1, updated_at = ? WHERE token_hash = ? AND free_state = 0'
  ).bind(now, tokenHash).run();
  if (changesOf(res) > 0) return { kind: 'free', amount: 1 };

  // Player state changed concurrently between the checks above.
  const cur = await db.prepare('SELECT free_state FROM players WHERE token_hash = ?').bind(tokenHash).first();
  if (!cur || cur.free_state !== 1) {
    await db.prepare('DELETE FROM ip_free_claims WHERE ip_hash = ?').bind(ipHash).run();
  }
  return null;
}

async function refundCharge(db, tokenHash, charge, now) {
  if (!charge || charge.amount <= 0) return;
  if (charge.kind === 'credits') {
    await db.prepare('UPDATE players SET tx_credits = tx_credits + ?, updated_at = ? WHERE token_hash = ?')
      .bind(charge.amount, now, tokenHash).run();
  } else {
    await db.prepare('UPDATE players SET free_txs_used = MAX(0, free_txs_used - ?), updated_at = ? WHERE token_hash = ?')
      .bind(charge.amount, now, tokenHash).run();
  }
}

async function fetchStateBase64(rpc, slotPubkey, attempts = 3) {
  for (let i = 0; i < attempts; i++) {
    try {
      const acct = await rpc.getAccountInfo(slotPubkey, 'processed');
      if (acct && Array.isArray(acct.data) && typeof acct.data[0] === 'string' && acct.data[0].length > 0) {
        return { acct, stateBase64: acct.data[0] };
      }
    } catch (err) {
      if (i === attempts - 1) throw err;
    }
    if (i < attempts - 1) await sleep(150);
  }
  return { acct: null, stateBase64: null };
}

export async function apiBoot(context) {
  const { env, request } = context;
  const now = nowSec();
  const { tokenHash, player } = await authenticate(context, now);
  const body = await readJsonBody(request);

  const cartId = typeof body.cartId === 'string' ? body.cartId : '';
  if (!Object.prototype.hasOwnProperty.call(CARTS, cartId)) {
    throw new ApiError(400, `cartId must be one of: ${Object.keys(CARTS).join(', ')}.`);
  }
  const config = requireArcadeConfig(env);
  const cartInfo = romForCart(config, cartId);
  const sponsor = await resolveSponsor(env, { requireSecret: true });
  const ipHash = await getIpHash(env, request);

  // 1. Fast-fail allowance check (no mutation yet).
  if (player.tx_credits <= 0) {
    if (player.free_state === 0) {
      const claim = await env.DB.prepare('SELECT 1 AS ok FROM ip_free_claims WHERE ip_hash = ?').bind(ipHash).first();
      if (claim) {
        await env.DB.prepare('UPDATE players SET free_state = 2, updated_at = ? WHERE token_hash = ? AND free_state = 0')
          .bind(now, tokenHash).run();
        throw new ApiError(402, FREE_CLAIMED_IP_ERROR, { code: 'NEED_TOPUP' });
      }
    } else if (player.free_state === 2 || (player.free_state === 1 && player.free_txs_used >= FREE_ATTEMPT_MAX_TXS)) {
      if (player.free_state === 1) {
        await env.DB.prepare('UPDATE players SET free_state = 2, updated_at = ? WHERE token_hash = ? AND free_state = 1 AND free_txs_used >= ?')
          .bind(now, tokenHash, FREE_ATTEMPT_MAX_TXS).run();
      }
      throw new ApiError(402, FREE_ATTEMPT_OVER_ERROR, { code: 'NEED_TOPUP' });
    }
  }

  // 2. Lease a pool slot before charging so POOL_BUSY never consumes allowance.
  const slot = await leaseSlot(env.DB, tokenHash, cartId, now);
  if (!slot) throw new ApiError(503, POOL_BUSY_ERROR, { code: 'POOL_BUSY' });

  // 3. Charge allowance atomically; release the slot if the charge loses a race.
  const charge = await chargeBoot(env.DB, tokenHash, ipHash, now);
  if (!charge) {
    await releaseSlot(env.DB, slot.slot_id, tokenHash);
    const cur = await getPlayer(env.DB, tokenHash);
    const overFree = cur && (cur.free_state === 2 || (cur.free_state === 1 && cur.free_txs_used >= FREE_ATTEMPT_MAX_TXS));
    throw new ApiError(402, overFree ? FREE_ATTEMPT_OVER_ERROR : FREE_CLAIMED_IP_ERROR, { code: 'NEED_TOPUP' });
  }

  // 4. Send [ComputeBudget, Init, StepFrame(bootJoy)] and return the fresh StateAcct.
  const rpc = new SolanaRpc(config.rpcUrl);
  let signature;
  let stateBase64;
  try {
    signature = await rpc.sendAndConfirm(sponsor.kp, [
      initIx(config.programId, cartInfo.romPubkey, slot.state_pubkey, sponsor.pubkey),
      stepFrameIx(config.programId, cartInfo.romPubkey, slot.state_pubkey, cartInfo.cart.bootJoy, 25000, 1, sponsor.pubkey),
    ], {
      cuLimit: 1_200_000,
      commitment: 'processed',
      preflightCommitment: 'processed',
      timeoutMs: 25000,
    });
    const fetched = await fetchStateBase64(rpc, slot.state_pubkey);
    if (!fetched.stateBase64) throw new Error('StateAcct missing after boot confirmation');
    const bytes = fromBase64(fetched.stateBase64);
    if (bytes.length < COMPACT_STATE_SIZE) throw new Error(`StateAcct too small (${bytes.length} bytes)`);
    if (bytes.length < STATE_SIZE) unpackStateBytes(bytes); // validate compact Zero-RLE
    stateBase64 = fetched.stateBase64;
  } catch (err) {
    console.error('boot tx failed:', err && err.message ? err.message : err);
    await refundCharge(env.DB, tokenHash, charge, nowSec());
    await releaseSlot(env.DB, slot.slot_id, tokenHash);
    const timedOut = err instanceof TxTimeoutError;
    throw new ApiError(timedOut ? 504 : 502, timedOut
      ? 'Solana confirmation timed out during boot; your credit was refunded.'
      : 'Solana transaction failed during boot; your credit was refunded.');
  }

  await env.DB.prepare('UPDATE pool_slots SET last_tx_sig = ? WHERE slot_id = ? AND leased_by = ?')
    .bind(signature, slot.slot_id, tokenHash).run();
  const fresh = await getPlayer(env.DB, tokenHash);
  return jsonResponse({
    ok: true,
    signature,
    slotPubkey: slot.state_pubkey,
    stateBase64,
    player: await buildPlayerView(env, fresh, { ipHash, now: nowSec() }),
  });
}

// ---------------------------------------------------------------------------
// POST /api/step
// ---------------------------------------------------------------------------
function validateFrame(frame, idx) {
  if (!frame || typeof frame !== 'object' || Array.isArray(frame)) {
    throw new ApiError(400, `frames[${idx}] must be an object.`);
  }
  const joypadMask = frame.joypadMask === undefined ? 0 : frame.joypadMask;
  if (!Number.isInteger(joypadMask) || joypadMask < 0 || joypadMask > 255) {
    throw new ApiError(400, `frames[${idx}].joypadMask must be an integer in 0..255.`);
  }
  const maxInsns = frame.maxInsns;
  if (!Number.isInteger(maxInsns) || maxInsns < 1 || maxInsns > 65535) {
    throw new ApiError(400, `frames[${idx}].maxInsns must be an integer in 1..65535.`);
  }
  const renderPpu = frame.renderPpu === undefined ? 1 : frame.renderPpu;
  if (renderPpu !== 0 && renderPpu !== 1) {
    throw new ApiError(400, `frames[${idx}].renderPpu must be 0 or 1.`);
  }
  return { joypadMask, maxInsns, renderPpu };
}

function validateInsns(value, label) {
  if (!Number.isInteger(value) || value < 1 || value > 65535) {
    throw new ApiError(400, `${label} must be an integer in 1..65535.`);
  }
  return value;
}

/** Charge txCount: paid credits first, then remaining free-run txs. */
async function chargeTxs(db, tokenHash, txCount, now) {
  let res = await db.prepare(
    'UPDATE players SET tx_credits = tx_credits - ?, updated_at = ? WHERE token_hash = ? AND tx_credits >= ?'
  ).bind(txCount, now, tokenHash, txCount).run();
  if (changesOf(res) > 0) return { kind: 'credits', amount: txCount };

  res = await db.prepare(
    `UPDATE players SET free_txs_used = free_txs_used + ?, updated_at = ?
     WHERE token_hash = ? AND free_state = 1 AND free_txs_used + ? <= ?`
  ).bind(txCount, now, tokenHash, txCount, FREE_ATTEMPT_MAX_TXS).run();
  if (changesOf(res) > 0) return { kind: 'free', amount: txCount };
  return null;
}

function outOfCreditsMessage(player) {
  if (player.free_state === 1) return FREE_ATTEMPT_OVER_ERROR;
  return 'Out of transaction credits. Send SOL to the sponsor wallet and run Check Top-Up to keep playing.';
}

/**
 * Update slot run stats + player best score + free-run Game Over transition.
 * Returns { gameOver, freeRunJustEnded }.
 */
async function recordTetrisOutcome(env, { slot, player, tokenHash, metrics, signature, now }) {
  const inGameNow = Boolean(metrics.inActiveGameplay);
  const wasInGame = slot.in_game_seen === 1;
  const seenNow = wasInGame || inGameNow;
  const gameOver = seenNow && Boolean(metrics.isGameOverScreen);

  const nextInGameSeen = seenNow ? 1 : 0;
  let runBestScore = slot.run_best_score;
  let runBestLines = slot.run_best_lines;
  let runBestLevel = slot.run_best_level;
  let playerBest = null;

  if (seenNow && metrics.score !== null && metrics.score > 0) {
    if (metrics.score > runBestScore) {
      runBestScore = metrics.score;
      runBestLines = metrics.lines;
      runBestLevel = metrics.level;
    }
    if (metrics.score > player.best_score) {
      playerBest = { score: metrics.score, lines: metrics.lines, level: metrics.level };
    }
  }

  const stmts = [
    env.DB.prepare(
      `UPDATE pool_slots SET in_game_seen = ?, run_best_score = ?, run_best_lines = ?, run_best_level = ?, last_tx_sig = ?
       WHERE slot_id = ? AND leased_by = ?`
    ).bind(nextInGameSeen, runBestScore, runBestLines, runBestLevel, signature, slot.slot_id, tokenHash),
  ];
  if (playerBest) {
    stmts.push(env.DB.prepare(
      `UPDATE players SET best_score = ?, best_lines = ?, best_level = ?, best_tx_sig = ?, best_state_pubkey = ?, updated_at = ?
       WHERE token_hash = ? AND best_score < ?`
    ).bind(playerBest.score, playerBest.lines, playerBest.level, signature, slot.state_pubkey, now, tokenHash, playerBest.score));
  }
  const freeRunJustEnded = gameOver && player.free_state === 1;
  if (freeRunJustEnded) {
    stmts.push(env.DB.prepare('UPDATE players SET free_state = 2, updated_at = ? WHERE token_hash = ? AND free_state = 1')
      .bind(now, tokenHash));
  }
  await env.DB.batch(stmts);
  return { gameOver, freeRunJustEnded };
}

export async function apiStep(context) {
  const { env, request } = context;
  const now = nowSec();
  const { tokenHash, player } = await authenticate(context, now);
  const body = await readJsonBody(request);

  const slotPubkey = typeof body.slotPubkey === 'string' ? body.slotPubkey.trim() : '';
  if (!isValidPubkey(slotPubkey)) throw new ApiError(400, 'slotPubkey must be a valid Base58 Solana address.');

  const slot = await env.DB.prepare('SELECT * FROM pool_slots WHERE state_pubkey = ?').bind(slotPubkey).first();
  if (!slot || slot.leased_by !== tokenHash) {
    throw new ApiError(409, 'This arcade cabinet is not leased to your session. Boot a cartridge first.');
  }
  if (slot.lease_expires_at < now) {
    throw new ApiError(409, 'Your arcade cabinet lease expired. Boot a cartridge to start a new run.');
  }

  const hasFrames = Array.isArray(body.frames);
  const hasBurst = Array.isArray(body.signBurst);
  if (hasFrames === hasBurst) {
    throw new ApiError(400, 'Provide exactly one of frames (1..16) or signBurst (1..8).');
  }

  const config = requireArcadeConfig(env);
  const cartInfo = romForCart(config, slot.cart_id);
  if (!cartInfo) throw new ApiError(409, 'This cabinet has an unknown cartridge; boot a cartridge again.');
  const sponsor = await resolveSponsor(env, { requireSecret: true });

  let cuLimit = 1_400_000;
  if (body.cuLimit !== undefined && body.cuLimit !== null) {
    if (!Number.isInteger(body.cuLimit) || body.cuLimit < 50_000 || body.cuLimit > 1_400_000) {
      throw new ApiError(400, 'cuLimit must be an integer in 50000..1400000.');
    }
    cuLimit = body.cuLimit;
  }

  let mode;
  let frames = null;
  let burst = null;
  if (hasFrames) {
    if (body.frames.length < 1 || body.frames.length > 16) {
      throw new ApiError(400, 'frames must contain 1..16 StepFrame instructions.');
    }
    frames = body.frames.map((f, i) => validateFrame(f, i));
    mode = 'frames';
  } else {
    if (body.signBurst.length < 1 || body.signBurst.length > 8) {
      throw new ApiError(400, 'signBurst must contain 1..8 transactions.');
    }
    burst = body.signBurst.map((sp, i) => {
      if (!sp || typeof sp !== 'object' || Array.isArray(sp)) {
        throw new ApiError(400, `signBurst[${i}] must be an object.`);
      }
      return {
        ix0Insns: validateInsns(sp.ix0Insns, `signBurst[${i}].ix0Insns`),
        ix1Insns: validateInsns(sp.ix1Insns, `signBurst[${i}].ix1Insns`),
      };
    });
    mode = 'burst';
  }

  const txCount = mode === 'frames' ? 1 : burst.length;
  const charge = await chargeTxs(env.DB, tokenHash, txCount, now);
  if (!charge) {
    if (player.free_state === 1 && player.free_txs_used >= FREE_ATTEMPT_MAX_TXS) {
      await env.DB.prepare('UPDATE players SET free_state = 2, updated_at = ? WHERE token_hash = ? AND free_state = 1 AND free_txs_used >= ?')
        .bind(now, tokenHash, FREE_ATTEMPT_MAX_TXS).run();
    }
    throw new ApiError(402, outOfCreditsMessage(player), { code: 'NEED_TOPUP' });
  }

  const ipHash = await getIpHash(env, request);
  await env.DB.prepare('UPDATE pool_slots SET lease_expires_at = ? WHERE slot_id = ? AND leased_by = ?')
    .bind(nowSec() + LEASE_TTL_SEC, slot.slot_id, tokenHash).run();

  const rpc = new SolanaRpc(config.rpcUrl);

  // -------------------------------------------------------------------------
  // Mode A: 1 tx carrying 1..16 StepFrame instructions
  // -------------------------------------------------------------------------
  if (mode === 'frames') {
    const ixs = frames.map((f) => stepFrameIx(
      config.programId, cartInfo.romPubkey, slotPubkey, f.joypadMask, f.maxInsns, f.renderPpu, sponsor.pubkey,
    ));
    let signature;
    try {
      signature = await rpc.sendAndConfirm(sponsor.kp, ixs, {
        cuLimit,
        commitment: 'processed',
        preflightCommitment: 'processed',
        timeoutMs: 25000,
      });
    } catch (err) {
      const errMsg = String(err && err.message ? err.message : err);
      console.error('step tx failed:', errMsg);
      await refundCharge(env.DB, tokenHash, charge, nowSec());
      const timedOut = err instanceof TxTimeoutError;
      const isCuOverflow = /ProgramFailedToComplete|Program failed to complete|exceeded CUs|ComputationalBudgetExceeded/i.test(errMsg);
      if (isCuOverflow) {
        throw new ApiError(422, 'Batch exceeded compute budget (ProgramFailedToComplete); credit refunded.', { code: 'CU_OVERFLOW' });
      }
      throw new ApiError(timedOut ? 504 : 502, timedOut
        ? 'Solana confirmation timed out during step; your credit was refunded.'
        : 'Solana transaction failed during step; your credit was refunded.');
    }

    let fetched;
    try {
      fetched = await fetchStateBase64(rpc, slotPubkey);
    } catch (err) {
      console.error('step state fetch failed:', err && err.message ? err.message : err);
      fetched = { acct: null, stateBase64: null };
    }
    if (!fetched.stateBase64) {
      throw new ApiError(502, 'Transaction landed but the cabinet state was unavailable; retry the step.');
    }
    const stateBytes = fromBase64(fetched.stateBase64);
    if (stateBytes.length < COMPACT_STATE_SIZE) {
      throw new ApiError(502, 'Cabinet state returned by RPC is malformed.');
    }
    let fullState;
    try {
      fullState = stateBytes.length >= STATE_SIZE ? stateBytes : unpackStateBytes(stateBytes);
    } catch {
      throw new ApiError(502, 'Cabinet state returned by RPC is malformed.');
    }

    let tetris = null;
    if (slot.cart_id === 'tetris') {
      if (fetched.acct.owner !== config.programId) {
        throw new ApiError(502, 'Cabinet state owner does not match the arcade program.');
      }
      const onchainRom = fullState.subarray(OFF_ROM_PUBKEY, OFF_ROM_PUBKEY + 32);
      let romNonZero = false;
      for (let i = 0; i < 32; i++) {
        if (onchainRom[i] !== 0) {
          romNonZero = true;
          break;
        }
      }
      if (romNonZero && b58encode(onchainRom) !== config.tetrisRomPubkey) {
        throw new ApiError(502, 'Cabinet state is pinned to a different ROM than the Tetris cartridge.');
      }

      const metrics = parseTetrisMetrics(fullState);
      const outcome = await recordTetrisOutcome(env, {
        slot, player, tokenHash, metrics, signature, now: nowSec(),
      });
      tetris = {
        score: metrics.score,
        lines: metrics.lines,
        level: metrics.level,
        gameOver: outcome.gameOver,
        freeRunJustEnded: outcome.freeRunJustEnded,
      };
    } else {
      await env.DB.prepare('UPDATE pool_slots SET last_tx_sig = ? WHERE slot_id = ? AND leased_by = ?')
        .bind(signature, slot.slot_id, tokenHash).run();
    }

    const fresh = await getPlayer(env.DB, tokenHash);
    return jsonResponse({
      ok: true,
      signature,
      stateBase64: fetched.stateBase64,
      tetris,
      player: await buildPlayerView(env, fresh, { ipHash, now: nowSec() }),
    });
  }

  // -------------------------------------------------------------------------
  // Mode B: 1..8 two-instruction signing transactions broadcast in parallel
  // -------------------------------------------------------------------------
  let bh;
  try {
    bh = await rpc.getLatestBlockhash('confirmed');
  } catch (err) {
    console.error('step burst blockhash failed:', err && err.message ? err.message : err);
    await refundCharge(env.DB, tokenHash, charge, nowSec());
    throw new ApiError(502, 'Solana RPC unavailable during burst; your credits were refunded.');
  }

  const signedTxs = [];
  try {
    for (const sp of burst) {
      signedTxs.push(await signLegacyTx(sponsor.kp, bh.blockhash, [
        setComputeUnitLimitIx(1_400_000),
        stepFrameIx(config.programId, cartInfo.romPubkey, slotPubkey, 0, sp.ix0Insns, 0, sponsor.pubkey),
        stepFrameIx(config.programId, cartInfo.romPubkey, slotPubkey, 0, sp.ix1Insns, 0, sponsor.pubkey),
      ]));
    }
  } catch (err) {
    console.error('step burst signing failed:', err && err.message ? err.message : err);
    await refundCharge(env.DB, tokenHash, charge, nowSec());
    throw new ApiError(500, 'Failed to sign burst transactions; your credits were refunded.');
  }

  // Broadcast in parallel with an 8ms stagger (tx i waits i*8ms before sending).
  const sendResults = await Promise.allSettled(signedTxs.map((tx, i) => (
    sleep(i * 8).then(() => rpc.sendTransaction(tx.b64, { encoding: 'base64', skipPreflight: true }))
  )));
  const sentSigs = [];
  let failedSends = 0;
  for (const res of sendResults) {
    if (res.status === 'fulfilled' && typeof res.value === 'string' && res.value.length > 0) {
      sentSigs.push(res.value);
    } else {
      failedSends++;
    }
  }

  if (sentSigs.length === 0) {
    await refundCharge(env.DB, tokenHash, charge, nowSec());
    throw new ApiError(502, 'Solana RPC failed to broadcast the burst; your credits were refunded.');
  }

  let confirmErr = null;
  try {
    await rpc.confirmSignatures(sentSigs, { commitment: 'processed', timeoutMs: 12000, pollMs: 80 });
  } catch (err) {
    confirmErr = err;
  }

  if (failedSends > 0) {
    await refundCharge(env.DB, tokenHash, { kind: charge.kind, amount: failedSends }, nowSec());
    throw new ApiError(502, `Solana RPC failed to broadcast ${failedSends} of ${burst.length} burst transactions; ${failedSends} credit(s) refunded.`);
  }
  if (confirmErr) {
    console.error('step burst confirm failed:', confirmErr && confirmErr.message ? confirmErr.message : confirmErr);
    const timedOut = confirmErr instanceof TxTimeoutError;
    throw new ApiError(timedOut ? 504 : 502, timedOut
      ? 'Timed out waiting for burst confirmation.'
      : 'A burst transaction failed on-chain.');
  }

  let fetched;
  try {
    fetched = await fetchStateBase64(rpc, slotPubkey);
  } catch (err) {
    console.error('step burst state fetch failed:', err && err.message ? err.message : err);
    fetched = { acct: null, stateBase64: null };
  }
  if (!fetched.stateBase64) {
    throw new ApiError(502, 'Burst landed but the cabinet state was unavailable.');
  }

  const lastSig = sentSigs[sentSigs.length - 1];
  await env.DB.prepare('UPDATE pool_slots SET last_tx_sig = ?, lease_expires_at = ? WHERE slot_id = ? AND leased_by = ?')
    .bind(lastSig, nowSec() + LEASE_TTL_SEC, slot.slot_id, tokenHash).run();

  const fresh = await getPlayer(env.DB, tokenHash);
  return jsonResponse({
    ok: true,
    signatures: sentSigs,
    stateBase64: fetched.stateBase64,
    player: await buildPlayerView(env, fresh, { ipHash, now: nowSec() }),
  });
}

// ---------------------------------------------------------------------------
// GET /api/leaderboard
// ---------------------------------------------------------------------------
export async function apiLeaderboard(context) {
  const { env } = context;
  const sponsor = await resolveSponsor(env);
  const rows = await env.DB.prepare(
    `SELECT sender_wallet, display_name, best_score, best_lines, best_level, best_tx_sig, best_state_pubkey, updated_at
     FROM players
     WHERE best_score > 0
     ORDER BY best_score DESC, updated_at ASC
     LIMIT 50`
  ).all();

  const entries = (rows.results || []).map((row, idx) => ({
    rank: idx + 1,
    displayName: row.display_name || (row.sender_wallet ? shortWallet(row.sender_wallet) : 'Anonymous'),
    walletShort: row.sender_wallet ? shortWallet(row.sender_wallet) : null,
    senderWallet: row.sender_wallet ?? null,
    score: row.best_score,
    lines: row.best_lines,
    level: row.best_level,
    txSig: row.best_tx_sig ?? null,
    statePubkey: row.best_state_pubkey ?? null,
    updatedAt: row.updated_at,
  }));

  return jsonResponse({ ok: true, sponsorPubkey: sponsor.pubkey, entries });
}
