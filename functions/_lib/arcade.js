/**
 * Shared business logic + D1 queries for the Chromatic sponsored Mainnet arcade.
 *
 * Flow: 1 free game per connection (360 move txs) -> sender-wallet 1:1 SOL
 * top-up games (5,000 lamports per game tx, never expires) -> verified on-chain
 * Tetris public leaderboard.
 */

import {
  LAMPORTS_PER_TX_CREDIT,
  FREE_ATTEMPT_MAX_TXS,
  STATE_SIZE,
  COMPACT_STATE_SIZE,
  OFF_FB,
  OFF_ROM_PUBKEY,
  OFF_AUTH_16,
  OFF_INITIALIZED,
  TETRIS_TITLE_FRAME265_SHA256,
  JITO_TIP_ACCOUNTS,
  unpackStateBytes,
  SolanaRpc,
  TxTimeoutError,
  TxFailedError,
  resolveConfig,
  isValidPubkey,
  b58decode,
  b58encode,
  fromBase64,
  bytesToHex,
  concatBytes,
  initIx,
  stepFrameIx,
  setComputeUnitLimitIx,
  signLegacyTx,
  transferSolIx,
  sendJitoBundle,
  nextUniqueCuLimit,
  parseTetrisMetrics,
  parseHopperMetrics,
  verifyEd25519,
  loadSponsorKeypair,
  sleep,
} from './solana.js';

/** Cartridge catalog: cartId -> ROM selector + Frame-0 boot joypad mask. */
export const CARTS = Object.freeze({
  tetris: { rom: 'tetris', bootJoy: 0x00 },
  bit_hopper: { rom: 'hopper', bootJoy: 0x00 },
});

export const WALLET_LINKED_ERROR =
  'This wallet is already linked to another browser session. Connect that wallet to recover your games, or use a different sending address.';
export const FREE_CLAIMED_IP_ERROR =
  'Free game already used on this connection. Add SOL to Compete… to keep playing.';
export const FREE_ATTEMPT_OVER_ERROR =
  'Free game complete! Save your sending wallet and add SOL to Compete… to keep playing.';
export const POOL_BUSY_ERROR =
  'All 5 arcade cabinets are currently in active games. Try again in a moment.';
export const NAME_REQUIRED_ERROR =
  'Enter your name (1–16 characters) for the leaderboard before starting.';
export const TETRIS_ONLY_ERROR =
  'Mainnet arcade cabinets run Tetris and Bit Hopper only; other cartridges run in local simulation.';

const TOKEN_RE = /^[0-9a-zA-Z]{32,128}$/;
const RECOVERY_MAX_SKEW_SEC = 300;
const RECOVERY_MESSAGE_PREFIX = 'gameboy.hrmt.cc recover ';
const DEFAULT_IP_SALT = 'chromatic-arcade-v1';
const PREWARM_PREFIX = '__prewarm__:';
export const DEAD_TAB_TTL_SEC = 180;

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

/** SHA-256 over canonical StateAcct bytes: header 0..80 + RAM 128..OFF_FB (excludes auth + framebuffer). */
async function canonicalStateSha256Hex(state22560) {
  return sha256Hex(concatBytes(state22560.subarray(0, 80), state22560.subarray(128, OFF_FB)));
}

/** True iff StateAcct's 16-byte authority prefix matches the sponsor pubkey. */
function sponsorAuthMatches(state22560, sponsorPubBytes) {
  for (let i = 0; i < 16; i++) {
    if (state22560[OFF_AUTH_16 + i] !== sponsorPubBytes[i]) return false;
  }
  return true;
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
      throw new ApiError(503, 'Arcade is temporarily unavailable. Try again in a moment.');
    }
  }
  if (!requireSecret && typeof env.SPONSOR_PUBKEY === 'string' && isValidPubkey(env.SPONSOR_PUBKEY)) {
    return { kp: null, pubkey: env.SPONSOR_PUBKEY };
  }
  throw new ApiError(503, 'Arcade is not configured yet. Try again in a moment.');
}

function requireArcadeConfig(env) {
  const config = resolveConfig(env);
  if (
    !isValidPubkey(config.programId)
    || !isValidPubkey(config.signerRomPubkey)
    || !isValidPubkey(config.tetrisRomPubkey)
    || !isValidPubkey(config.hopperRomPubkey)
  ) {
    throw new ApiError(503, 'Arcade is temporarily unavailable. Try again in a moment.');
  }
  return config;
}

function romForCart(config, cartId) {
  const cart = Object.prototype.hasOwnProperty.call(CARTS, cartId) ? CARTS[cartId] : null;
  if (!cart) return null;
  const romPubkey = cart.rom === 'tetris'
    ? config.tetrisRomPubkey
    : cart.rom === 'hopper'
      ? config.hopperRomPubkey
      : config.signerRomPubkey;
  return { cart, romPubkey };
}

// ---------------------------------------------------------------------------
// D1 helpers
// ---------------------------------------------------------------------------
function changesOf(result) {
  return result && result.meta && typeof result.meta.changes === 'number' ? result.meta.changes : 0;
}

async function getPoolAvailable(db, now = nowSec()) {
  const row = await db.prepare(
    "SELECT COUNT(*) AS n FROM pool_slots WHERE leased_by IS NULL OR leased_by LIKE '__prewarm__:%' OR (lease_expires_at > 0 AND lease_expires_at <= ?)"
  ).bind(now).first();
  return Number(row ? row.n : 0);
}

function isUniqueViolation(err) {
  const msg = String(err && err.message ? err.message : err);
  if (/UNIQUE constraint failed/i.test(msg)) return true;
  return err && (err.errcode === 1555 || err.errcode === 2067 || err.code === 'SQLITE_CONSTRAINT_PRIMARYKEY' || err.code === 'SQLITE_CONSTRAINT_UNIQUE');
}

async function getPlayer(db, tokenHash) {
  return db.prepare('SELECT * FROM players WHERE token_hash = ?').bind(tokenHash).first();
}

const GAME_SCORES_SCHEMA = [
  `CREATE TABLE IF NOT EXISTS player_game_scores (
    token_hash TEXT NOT NULL,
    cart_id TEXT NOT NULL,
    best_score INTEGER NOT NULL DEFAULT 0,
    best_lines INTEGER NOT NULL DEFAULT 0,
    best_level INTEGER NOT NULL DEFAULT 0,
    best_tx_sig TEXT,
    best_state_pubkey TEXT,
    updated_at INTEGER NOT NULL,
    PRIMARY KEY (token_hash, cart_id)
  )`,
  'CREATE INDEX IF NOT EXISTS idx_game_scores_lb ON player_game_scores(cart_id, best_score DESC, updated_at ASC)',
];

function isMissingGameScoresTable(err) {
  const msg = String(err && err.message ? err.message : err);
  return /no such table:\s*player_game_scores/i.test(msg);
}

/** Lazily create `player_game_scores` for databases that only applied 0001_arcade.sql. */
async function ensureGameScoresSchema(db) {
  for (const sql of GAME_SCORES_SCHEMA) {
    try {
      await db.prepare(sql).run();
    } catch (err) {
      console.warn('ensureGameScoresSchema failed:', err && err.message ? err.message : err);
    }
  }
}

async function withGameScoresSchema(db, fn) {
  try {
    return await fn();
  } catch (err) {
    if (!isMissingGameScoresTable(err)) throw err;
    await ensureGameScoresSchema(db);
    return await fn();
  }
}

const SQL_GAME_SCORE_UPSERT = `INSERT INTO player_game_scores
  (token_hash, cart_id, best_score, best_lines, best_level, best_tx_sig, best_state_pubkey, updated_at)
  VALUES (?, ?, ?, ?, ?, ?, ?, ?)
  ON CONFLICT(token_hash, cart_id) DO UPDATE SET
    best_score = excluded.best_score,
    best_lines = excluded.best_lines,
    best_level = excluded.best_level,
    best_tx_sig = excluded.best_tx_sig,
    best_state_pubkey = excluded.best_state_pubkey,
    updated_at = excluded.updated_at
  WHERE player_game_scores.best_score < excluded.best_score`;

async function getGameScore(db, tokenHash, cartId) {
  return withGameScoresSchema(db, () => db.prepare(
    'SELECT best_score, best_lines, best_level, best_tx_sig FROM player_game_scores WHERE token_hash = ? AND cart_id = ?'
  ).bind(tokenHash, cartId).first());
}

async function getGameScoresForToken(db, tokenHash) {
  return withGameScoresSchema(db, () => db.prepare(
    'SELECT * FROM player_game_scores WHERE token_hash = ?'
  ).bind(tokenHash).all());
}

async function authenticate(context, now) {
  const token = getBearerToken(context.request);
  if (!token) {
    throw new ApiError(401, 'Your player session is missing or invalid. Reload the page and try again.');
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
    .prepare('SELECT state_pubkey, cart_id FROM pool_slots WHERE leased_by = ? ORDER BY slot_id ASC LIMIT 1')
    .bind(player.token_hash)
    .first();
  const hopperBest = await getGameScore(env.DB, player.token_hash, 'bit_hopper');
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
    activeCartId: activeSlot ? (activeSlot.cart_id || 'tetris') : null,
    gameBests: {
      tetris: {
        bestScore: player.best_score,
        bestLines: player.best_lines,
        bestLevel: player.best_level,
        bestTxSig: player.best_tx_sig ?? null,
      },
      bit_hopper: {
        bestScore: hopperBest?.best_score ?? 0,
        bestLines: hopperBest?.best_lines ?? 0,
        bestLevel: hopperBest?.best_level ?? 0,
        bestTxSig: hopperBest?.best_tx_sig ?? null,
      },
    },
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

  return jsonResponse({
    ok: true,
    arcadeEnabled: true,
    sponsorPubkey: sponsor.pubkey,
    lamportsPerCredit: LAMPORTS_PER_TX_CREDIT,
    freeMaxTxs: FREE_ATTEMPT_MAX_TXS,
    poolTotal: Number(totalRow ? totalRow.n : 0),
    poolAvailable: await getPoolAvailable(env.DB, now),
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

  // Move the old owner's per-game bests onto the caller's token_hash, keeping the higher
  // best_score per cart_id, then delete the old owner's rows. D1 batch is atomic.
  const oldScores = (await getGameScoresForToken(env.DB, owner.token_hash)).results || [];
  const scoreMergeStmts = oldScores.map((row) => env.DB.prepare(
    `INSERT INTO player_game_scores
       (token_hash, cart_id, best_score, best_lines, best_level, best_tx_sig, best_state_pubkey, updated_at)
     VALUES (?, ?, ?, ?, ?, ?, ?, ?)
     ON CONFLICT(token_hash, cart_id) DO UPDATE SET
       best_score = CASE WHEN excluded.best_score > player_game_scores.best_score THEN excluded.best_score ELSE player_game_scores.best_score END,
       best_lines = CASE WHEN excluded.best_score > player_game_scores.best_score THEN excluded.best_lines ELSE player_game_scores.best_lines END,
       best_level = CASE WHEN excluded.best_score > player_game_scores.best_score THEN excluded.best_level ELSE player_game_scores.best_level END,
       best_tx_sig = CASE WHEN excluded.best_score > player_game_scores.best_score THEN excluded.best_tx_sig ELSE player_game_scores.best_tx_sig END,
       best_state_pubkey = CASE WHEN excluded.best_score > player_game_scores.best_score THEN excluded.best_state_pubkey ELSE player_game_scores.best_state_pubkey END,
       updated_at = CASE WHEN excluded.best_score > player_game_scores.best_score THEN excluded.updated_at ELSE player_game_scores.updated_at END`
  ).bind(
    callerTokenHash, row.cart_id, row.best_score, row.best_lines, row.best_level,
    row.best_tx_sig ?? null, row.best_state_pubkey ?? null, row.updated_at,
  ));
  scoreMergeStmts.push(env.DB.prepare('DELETE FROM player_game_scores WHERE token_hash = ?').bind(owner.token_hash));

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
    ...scoreMergeStmts,
  ]);
}

export async function apiRegisterWallet(context) {
  const { env, request } = context;
  const now = nowSec();
  const { tokenHash, player } = await authenticate(context, now);
  const body = await readJsonBody(request);

  const senderWallet = typeof body.senderWallet === 'string' ? body.senderWallet.trim() : '';
  if (!isValidPubkey(senderWallet)) {
    throw new ApiError(400, 'Enter a valid Solana sending wallet address.');
  }
  const sponsor = await resolveSponsor(env);
  if (senderWallet === sponsor.pubkey) {
    throw new ApiError(400, 'That wallet cannot be used as your sending wallet.');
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
    throw new ApiError(400, 'Save your sending wallet before checking for deposits.');
  }
  const config = requireArcadeConfig(env);
  const sponsor = await resolveSponsor(env, { requireSecret: true });
  const rpc = new SolanaRpc(config.rpcUrl);

  let sigInfos;
  try {
    sigInfos = await rpc.getSignaturesForAddress(sponsor.pubkey, { limit: 40 });
  } catch (err) {
    console.error('check-topup getSignaturesForAddress failed:', err && err.message ? err.message : err);
    throw new ApiError(502, 'Could not check for deposits right now. Try again in a moment.');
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
async function leaseSlot(db, tokenHash, cartId, now = nowSec()) {
  const expiresAt = now + DEAD_TAB_TTL_SEC;
  for (let attempt = 0; attempt < 3; attempt++) {
    const cand = await db.prepare(
      `SELECT slot_id, state_pubkey, leased_by, last_tx_sig FROM pool_slots
       WHERE leased_by IS NULL OR leased_by = ? OR leased_by LIKE '__prewarm__:%' OR (lease_expires_at > 0 AND lease_expires_at <= ?)
       ORDER BY CASE WHEN leased_by = ? THEN 0
                     WHEN leased_by IS NULL THEN 1
                     WHEN leased_by LIKE '__prewarm__:%' THEN 2
                     ELSE 3 END,
                lease_expires_at ASC, slot_id ASC
       LIMIT 1`
    ).bind(tokenHash, now, tokenHash).first();
    if (!cand) return null;
    const wasPrewarming = typeof cand.leased_by === 'string' && cand.leased_by.startsWith(PREWARM_PREFIX);
    const res = await db.prepare(
      `UPDATE pool_slots SET leased_by = ?, cart_id = ?, lease_expires_at = ?,
         in_game_seen = 0, run_best_score = 0, run_best_lines = 0, run_best_level = 0, last_tx_sig = NULL
       WHERE slot_id = ? AND (leased_by IS NULL OR leased_by = ? OR leased_by LIKE '__prewarm__:%' OR (lease_expires_at > 0 AND lease_expires_at <= ?))`
    ).bind(tokenHash, cartId, expiresAt, cand.slot_id, tokenHash, now).run();
    if (changesOf(res) > 0) {
      return {
        slot_id: cand.slot_id,
        state_pubkey: cand.state_pubkey,
        wasPrewarming,
        prewarmPendingSig: wasPrewarming && typeof cand.last_tx_sig === 'string' && cand.last_tx_sig ? cand.last_tx_sig : null,
      };
    }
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

async function sendAndConfirmPreSigned(rpc, signedTx, { skipPreflight = true, timeoutMs = 25000, pollMs = 60 } = {}) {
  const okSet = new Set(['processed', 'confirmed', 'finalized']);
  try {
    await rpc.sendTransaction(signedTx.b64, { skipPreflight, preflightCommitment: 'processed' });
  } catch (err) {
    const msg = String(err && err.message ? err.message : err);
    if (!/AlreadyProcessed|already been processed/i.test(msg)) throw err;
  }
  const sig = signedTx.signature;
  const start = Date.now();
  let lastSend = start;
  while (Date.now() - start < timeoutMs) {
    const value = await rpc.getSignatureStatuses([sig]);
    const v = value ? value[0] : null;
    if (v) {
      if (v.err) throw new TxFailedError(sig, v.err);
      if (v.confirmationStatus && okSet.has(v.confirmationStatus)) return sig;
    }
    if (Date.now() - lastSend >= 2000) {
      lastSend = Date.now();
      rpc.sendTransaction(signedTx.b64, { skipPreflight: true }).catch(() => {});
    }
    await sleep(pollMs);
  }
  throw new TxTimeoutError(sig);
}

/**
 * Execute 1..5 ordered sub-transaction instruction batches.
 * Fast-path: submit all txs as one atomic Jito bundle (with a 1,000-lamport tip on the last tx),
 * polling for confirmation; if accepted by Jito (`sent === true`) and unconfirmed after 1,250ms,
 * falls back by re-sending the IDENTICAL pre-signed wire bytes sequentially via SolanaRpc so a
 * delayed Jito bundle can never double-execute. If Jito rejects `sendBundle` (`sent === false`),
 * signs fresh non-tip sequential transactions.
 */
async function executeOrderedTxBatches(rpc, sponsorKp, batchIxArrays, {
  cuLimit = 1_400_000,
  skipPreflight = true,
  jitoBundleUrls = [],
  timeoutMs = 25000,
  pollMs = 60,
  beforeSendSigned = null,
} = {}) {
  if (batchIxArrays.length >= 2 && Array.isArray(jitoBundleUrls) && jitoBundleUrls.length > 0) {
    let bh = null;
    try {
      bh = await rpc.getLatestBlockhashCached('confirmed');
    } catch {
      bh = null;
    }
    if (bh) {
      const tipAcct = JITO_TIP_ACCOUNTS[crypto.getRandomValues(new Uint8Array(1))[0] % JITO_TIP_ACCOUNTS.length];
      const k = batchIxArrays.length;
      const signed = [];
      for (let idx = 0; idx < k; idx++) {
        const ixs = [
          setComputeUnitLimitIx(nextUniqueCuLimit(cuLimit)),
          ...batchIxArrays[idx],
          ...(idx === k - 1 ? [transferSolIx(sponsorKp.pubkey, tipAcct, 1000)] : []),
        ];
        signed.push(await signLegacyTx(sponsorKp, bh.blockhash, ixs));
      }
      const sigs = signed.map((s) => s.signature);
      if (beforeSendSigned && !(await beforeSendSigned(sigs[sigs.length - 1]))) {
        return { confirmedSigs: [], aborted: true };
      }
      const sent = await sendJitoBundle(jitoBundleUrls, signed.map((s) => s.b64));
      if (sent) {
        const okSet = new Set(['processed', 'confirmed', 'finalized']);
        const pollStart = Date.now();
        let everSawAny = false;
        let allDone = false;
        while (Date.now() - pollStart < 1250) {
          const statuses = await rpc.getSignatureStatuses(sigs);
          let all = true;
          for (let i = 0; i < sigs.length; i++) {
            const v = statuses ? statuses[i] : null;
            if (v) everSawAny = true;
            if (v && v.err) {
              const e = new TxFailedError(sigs[i], v.err);
              e.confirmedSigs = [];
              throw e;
            }
            if (!v || !v.confirmationStatus || !okSet.has(v.confirmationStatus)) all = false;
          }
          if (all) {
            allDone = true;
            break;
          }
          await sleep(pollMs);
        }
        if (allDone) return { confirmedSigs: sigs };
        if (everSawAny) {
          // Some txs already landed: keep polling instead of re-sending conflicting txs.
          while (Date.now() - pollStart < timeoutMs) {
            await sleep(pollMs);
            const statuses = await rpc.getSignatureStatuses(sigs);
            let all = true;
            for (let i = 0; i < sigs.length; i++) {
              const v = statuses ? statuses[i] : null;
              if (v && v.err) {
                const e = new TxFailedError(sigs[i], v.err);
                e.confirmedSigs = [];
                throw e;
              }
              if (!v || !v.confirmationStatus || !okSet.has(v.confirmationStatus)) all = false;
            }
            if (all) return { confirmedSigs: sigs };
          }
          throw new TxTimeoutError(sigs.join(','));
        }
        // Jito accepted sendBundle HTTP 200, but 0 txs landed after 1.25s (e.g. non-Jito leader):
        // re-send the IDENTICAL signed bytes sequentially so Solana signature dedup prevents 2x execution!
        const confirmedSigs = [];
        for (let i = 0; i < signed.length; i++) {
          try {
            const sig = await sendAndConfirmPreSigned(rpc, signed[i], { skipPreflight, timeoutMs, pollMs });
            confirmedSigs.push(sig);
          } catch (err) {
            if (err && typeof err === 'object') err.confirmedSigs = confirmedSigs;
            throw err;
          }
        }
        return { confirmedSigs };
      }
    }
  }

  if (beforeSendSigned) {
    const bh = await rpc.getLatestBlockhashCached('confirmed');
    const signed = [];
    for (let i = 0; i < batchIxArrays.length; i++) {
      const ixs = [setComputeUnitLimitIx(nextUniqueCuLimit(cuLimit)), ...batchIxArrays[i]];
      signed.push(await signLegacyTx(sponsorKp, bh.blockhash, ixs));
    }
    if (!(await beforeSendSigned(signed[signed.length - 1].signature))) {
      return { confirmedSigs: [], aborted: true };
    }
    const confirmedSigs = [];
    for (let i = 0; i < signed.length; i++) {
      try {
        const sig = await sendAndConfirmPreSigned(rpc, signed[i], { skipPreflight, timeoutMs, pollMs });
        confirmedSigs.push(sig);
      } catch (err) {
        if (err && typeof err === 'object') err.confirmedSigs = confirmedSigs;
        throw err;
      }
    }
    return { confirmedSigs };
  }

  const confirmedSigs = [];
  for (let i = 0; i < batchIxArrays.length; i++) {
    try {
      const sig = await rpc.sendAndConfirm(sponsorKp, batchIxArrays[i], {
        cuLimit,
        commitment: 'processed',
        skipPreflight,
        preflightCommitment: 'processed',
        cacheBlockhash: true,
        uniqueCuNonce: true,
        timeoutMs,
      });
      confirmedSigs.push(sig);
    } catch (err) {
      if (err && typeof err === 'object') err.confirmedSigs = confirmedSigs;
      throw err;
    }
  }
  return { confirmedSigs };
}

/**
 * Best-effort background prewarm: Init + 265 deterministic frames to the Tetris title screen
 * (Frame 265), leaving the cabinet ready for a 1-tx boot. Claims the slot with a `__prewarm__:`
 * sentinel so pool availability keeps counting it as free, records each in-flight group's final
 * tx signature in `last_tx_sig`, and aborts before sending if the slot is taken.
 */
export async function prewarmSlotToTitleScreen(env, { slotId, statePubkey }) {
  try {
    const config = requireArcadeConfig(env);
    const cartInfo = romForCart(config, 'tetris');
    const sponsor = await resolveSponsor(env, { requireSecret: true });
    const rpc = new SolanaRpc(config.rpcUrl);
    const sentinel = PREWARM_PREFIX + bytesToHex(crypto.getRandomValues(new Uint8Array(8)));
    const claim = await env.DB.prepare(
      'UPDATE pool_slots SET leased_by = ?, cart_id = NULL, lease_expires_at = ?, last_tx_sig = NULL WHERE slot_id = ? AND leased_by IS NULL'
    ).bind(sentinel, nowSec() + 30, slotId).run();
    if (changesOf(claim) === 0) return { ok: false, reason: 'busy' };
    try {
      const prog = config.programId;
      const rom = cartInfo.romPubkey;
      const sp = sponsor.pubkey;
      const sf = (joy, insns, render) => stepFrameIx(prog, rom, statePubkey, joy, insns, render, sp);
      const batches = [];
      batches.push([initIx(prog, rom, statePubkey, sp), sf(0, 25000, 0), sf(0, 25000, 0)]);
      batches.push([sf(0, 25000, 0), sf(0, 25000, 0), sf(0, 17000, 0), sf(0, 17000, 0), sf(0, 17000, 0)]);
      for (let f = 8; f <= 255; f += 14) {
        const chunk = [];
        for (let k = f; k < f + 14 && k <= 255; k++) chunk.push(sf(0, 17000, 0));
        batches.push(chunk);
      }
      batches.push([sf(0x80, 17000, 0), sf(0, 17000, 0), sf(0, 17000, 0), sf(0, 17000, 0)]);
      batches.push([
        sf(0, 17000, 0), sf(0, 17000, 0), sf(0, 17000, 0),
        sf(0, 17000, 0), sf(0, 17000, 0), sf(0, 17000, 1),
      ]);
      for (let i = 0; i < batches.length; i += 5) {
        const res = await executeOrderedTxBatches(rpc, sponsor.kp, batches.slice(i, i + 5), {
          cuLimit: 1_400_000,
          skipPreflight: true,
          jitoBundleUrls: config.jitoBundleUrls,
          timeoutMs: 20000,
          pollMs: 260,
          beforeSendSigned: async (lastSig) => {
            const guard = await env.DB.prepare(
              'UPDATE pool_slots SET last_tx_sig = ?, lease_expires_at = ? WHERE slot_id = ? AND leased_by = ?'
            ).bind(lastSig, nowSec() + 30, slotId, sentinel).run();
            return changesOf(guard) > 0;
          },
        });
        if (res.aborted) return { ok: false, reason: 'preempted' };
      }
      return { ok: true };
    } finally {
      await env.DB.prepare(
        'UPDATE pool_slots SET leased_by = NULL, cart_id = NULL, lease_expires_at = 0, last_tx_sig = NULL WHERE slot_id = ? AND leased_by = ?'
      ).bind(slotId, sentinel).run().catch(() => {});
    }
  } catch (err) {
    console.warn('prewarm failed:', err && err.message ? err.message : err);
  }
}

export async function apiBoot(context) {
  const { env, request } = context;
  const now = nowSec();
  const { tokenHash, player } = await authenticate(context, now);
  const body = await readJsonBody(request);

  const cartId = body.cartId === undefined ? 'tetris' : body.cartId;
  if (cartId !== 'tetris' && cartId !== 'bit_hopper') {
    throw new ApiError(400, TETRIS_ONLY_ERROR);
  }
  const cleanName = typeof body.displayName === 'string' ? sanitizeDisplayName(body.displayName) : '';
  const effectiveName = cleanName || (player.display_name || '');
  if (!effectiveName) {
    throw new ApiError(400, NAME_REQUIRED_ERROR, { code: 'NAME_REQUIRED' });
  }
  if (cleanName && cleanName !== player.display_name) {
    await env.DB.prepare('UPDATE players SET display_name = ?, updated_at = ? WHERE token_hash = ?')
      .bind(cleanName, now, tokenHash).run();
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

  // 4. Fast path: a cabinet pre-warmed at the Tetris title screen (Frame 265) boots with a
  //    single tx that steps 1..6 title-screen frames. Cold path (exact existing behavior):
  //    Tx #1: [ComputeBudget, Init, StepFrame(bootJoy, 25000, 0), StepFrame(bootJoy, 25000, 1)].
  //    Tx #2 (best-effort): fast-forward frames 2..7 to the first visible LCD-on Tetris screen
  //    (ffe1 = 0x25), landing on lastInsns ~16,608. Both txs stay inside the single boot charge.
  const rpc = new SolanaRpc(config.rpcUrl);
  let sig1 = null;
  let sig2 = null;
  let stateBase64 = null;
  let prewarmed = false;

  if (slot.wasPrewarming) {
    if (slot.prewarmPendingSig) {
      await rpc.confirmSignatures([slot.prewarmPendingSig], {
        commitment: 'processed',
        timeoutMs: 2500,
        pollMs: 60,
      }).catch(() => {});
    } else {
      await sleep(300);
    }
  }

  let prewarmHit = false;
  if (cartId === 'tetris' && body.fastForward !== false) {
    try {
      const probe = await fetchStateBase64(rpc, slot.state_pubkey, 1);
      const probeBytes = probe.stateBase64 ? fromBase64(probe.stateBase64) : null;
      if (probeBytes && probeBytes.length >= COMPACT_STATE_SIZE && probe.acct?.owner === config.programId) {
        const full = probeBytes.length >= STATE_SIZE ? probeBytes : unpackStateBytes(probeBytes);
        if (
          full[OFF_INITIALIZED] === 1
          && b58encode(full.subarray(OFF_ROM_PUBKEY, OFF_ROM_PUBKEY + 32)) === cartInfo.romPubkey
          && sponsorAuthMatches(full, sponsor.kp.pubBytes)
          && (await canonicalStateSha256Hex(full)) === TETRIS_TITLE_FRAME265_SHA256
        ) {
          prewarmHit = true;
        }
      }
    } catch {
      prewarmHit = false;
    }
  }

  try {
    if (prewarmHit) {
      const jitter = 1 + (crypto.getRandomValues(new Uint8Array(1))[0] % 6);
      const ixs = Array.from({ length: jitter }, (_, k) => stepFrameIx(
        config.programId, cartInfo.romPubkey, slot.state_pubkey, 0, 17000, k === jitter - 1 ? 1 : 0, sponsor.pubkey,
      ));
      sig1 = await rpc.sendAndConfirm(sponsor.kp, ixs, {
        cuLimit: 1_400_000,
        commitment: 'processed',
        skipPreflight: true,
        cacheBlockhash: true,
        uniqueCuNonce: true,
        timeoutMs: 25000,
      });
      const fetched = await fetchStateBase64(rpc, slot.state_pubkey);
      if (!fetched.stateBase64) throw new Error('StateAcct missing after boot confirmation');
      stateBase64 = fetched.stateBase64;
      prewarmed = true;
    } else {
      sig1 = await rpc.sendAndConfirm(sponsor.kp, [
        initIx(config.programId, cartInfo.romPubkey, slot.state_pubkey, sponsor.pubkey),
        stepFrameIx(config.programId, cartInfo.romPubkey, slot.state_pubkey, cartInfo.cart.bootJoy, 25000, 0, sponsor.pubkey),
        stepFrameIx(config.programId, cartInfo.romPubkey, slot.state_pubkey, cartInfo.cart.bootJoy, 25000, 1, sponsor.pubkey),
      ], {
        cuLimit: 1_400_000,
        commitment: 'processed',
        preflightCommitment: 'processed',
        timeoutMs: 25000,
      });

      if (cartId === 'tetris' && body.fastForward !== false) {
        try {
          sig2 = await rpc.sendAndConfirm(sponsor.kp, [
            stepFrameIx(config.programId, cartInfo.romPubkey, slot.state_pubkey, 0, 25000, 0, sponsor.pubkey),
            stepFrameIx(config.programId, cartInfo.romPubkey, slot.state_pubkey, 0, 25000, 0, sponsor.pubkey),
            stepFrameIx(config.programId, cartInfo.romPubkey, slot.state_pubkey, 0, 17000, 0, sponsor.pubkey),
            stepFrameIx(config.programId, cartInfo.romPubkey, slot.state_pubkey, 0, 17000, 0, sponsor.pubkey),
            stepFrameIx(config.programId, cartInfo.romPubkey, slot.state_pubkey, 0, 17000, 1, sponsor.pubkey),
          ], {
            cuLimit: 1_400_000,
            commitment: 'processed',
            preflightCommitment: 'processed',
            timeoutMs: 25000,
          });
        } catch (err) {
          console.warn('boot fast-forward failed:', err && err.message ? err.message : err);
          sig2 = null;
        }
      }

      const fetched = await fetchStateBase64(rpc, slot.state_pubkey);
      if (!fetched.stateBase64) throw new Error('StateAcct missing after boot confirmation');
      const bytes = fromBase64(fetched.stateBase64);
      if (bytes.length < COMPACT_STATE_SIZE) throw new Error(`StateAcct too small (${bytes.length} bytes)`);
      if (bytes.length < STATE_SIZE) unpackStateBytes(bytes); // validate compact Zero-RLE
      stateBase64 = fetched.stateBase64;
    }
  } catch (err) {
    console.error('boot tx failed:', err && err.message ? err.message : err);
    await refundCharge(env.DB, tokenHash, charge, nowSec());
    await releaseSlot(env.DB, slot.slot_id, tokenHash);
    const timedOut = err instanceof TxTimeoutError;
    throw new ApiError(timedOut ? 504 : 502, timedOut
      ? 'Solana confirmation timed out; your game allowance was not charged.'
      : 'Solana transaction failed; your game allowance was not charged.');
  }

  const signature = sig2 || sig1;
  const bootSignatures = sig2 ? [sig1, sig2] : [sig1];
  const doneNow = nowSec();

  await env.DB.prepare('UPDATE pool_slots SET last_tx_sig = ?, lease_expires_at = ? WHERE slot_id = ? AND leased_by = ?')
    .bind(signature, doneNow + DEAD_TAB_TTL_SEC, slot.slot_id, tokenHash).run();
  const fresh = await getPlayer(env.DB, tokenHash);
  const payload = {
    ok: true,
    cartId,
    signature,
    bootSignatures,
    slotPubkey: slot.state_pubkey,
    stateBase64,
    poolAvailable: await getPoolAvailable(env.DB, doneNow),
    player: await buildPlayerView(env, fresh, { ipHash, now: doneNow }),
  };
  if (prewarmed) payload.prewarmed = true;
  return jsonResponse(payload);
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
  return 'Out of games. Send SOL to Compete… and click Check Deposit to add more games.';
}

/**
 * Update slot run stats + per-game best score, and release the cabinet on Game Over
 * (both free and paid runs). Tetris keeps updating `players.best_score`; Bit Hopper
 * records only in `player_game_scores` so the two leaderboards stay independent.
 * Returns { gameOver, freeRunJustEnded, runBestScore }.
 */
async function recordGameOutcome(env, { slot, player, tokenHash, metrics, signature, now, cartId = 'tetris' }) {
  const isHopper = cartId === 'bit_hopper';
  const inGameNow = Boolean(metrics.inActiveGameplay);
  const wasInGame = slot.in_game_seen === 1;
  const seenNow = wasInGame || inGameNow;
  const gameOver = seenNow && Boolean(metrics.isGameOverScreen);

  let runBestScore = slot.run_best_score || 0;
  let runBestLines = slot.run_best_lines || 0;
  let runBestLevel = slot.run_best_level || 0;
  const scoreNow = metrics.score;

  if (seenNow && scoreNow !== null && scoreNow > 0 && scoreNow > runBestScore) {
    runBestScore = scoreNow;
    runBestLines = metrics.lines;
    runBestLevel = metrics.level;
  }

  // On the Game Over frame the score may already be cleared; the run's peak still counts.
  const finalRunScore = gameOver ? Math.max(runBestScore, scoreNow || 0) : runBestScore;

  let prevHopperBest = 0;
  if (isHopper && seenNow) {
    const hopperBest = await getGameScore(env.DB, tokenHash, 'bit_hopper');
    prevHopperBest = Number(hopperBest?.best_score || 0);
  }

  const stmts = [];
  if (gameOver) {
    stmts.push(env.DB.prepare(
      `UPDATE pool_slots SET leased_by = NULL, cart_id = NULL, lease_expires_at = 0,
         in_game_seen = 0, run_best_score = 0, run_best_lines = 0, run_best_level = 0, last_tx_sig = ?
       WHERE slot_id = ? AND leased_by = ?`
    ).bind(signature, slot.slot_id, tokenHash));
  } else {
    stmts.push(env.DB.prepare(
      `UPDATE pool_slots SET lease_expires_at = ?, in_game_seen = ?, run_best_score = ?, run_best_lines = ?, run_best_level = ?, last_tx_sig = ?
       WHERE slot_id = ? AND leased_by = ?`
    ).bind(now + DEAD_TAB_TTL_SEC, seenNow ? 1 : 0, finalRunScore, runBestLines, runBestLevel, signature, slot.slot_id, tokenHash));
  }
  if (isHopper) {
    if (seenNow && finalRunScore > prevHopperBest) {
      stmts.push(env.DB.prepare(SQL_GAME_SCORE_UPSERT).bind(
        tokenHash, 'bit_hopper', finalRunScore, runBestLines, runBestLevel, signature, slot.state_pubkey, now,
      ));
    }
  } else {
    if (seenNow && finalRunScore > player.best_score) {
      stmts.push(env.DB.prepare(
        `UPDATE players SET best_score = ?, best_lines = ?, best_level = ?, best_tx_sig = ?, best_state_pubkey = ?, updated_at = ?
         WHERE token_hash = ? AND best_score < ?`
      ).bind(finalRunScore, runBestLines, runBestLevel, signature, slot.state_pubkey, now, tokenHash, finalRunScore));
    }
    if (seenNow && finalRunScore > 0) {
      stmts.push(env.DB.prepare(SQL_GAME_SCORE_UPSERT).bind(
        tokenHash, 'tetris', finalRunScore, runBestLines, runBestLevel, signature, slot.state_pubkey, now,
      ));
    }
  }
  const freeRunJustEnded = gameOver && player.free_state === 1;
  if (freeRunJustEnded) {
    stmts.push(env.DB.prepare('UPDATE players SET free_state = 2, updated_at = ? WHERE token_hash = ? AND free_state = 1')
      .bind(now, tokenHash));
  }
  try {
    await env.DB.batch(stmts);
  } catch (err) {
    if (!isMissingGameScoresTable(err)) throw err;
    await ensureGameScoresSchema(env.DB);
    await env.DB.batch(stmts);
  }
  return { gameOver, freeRunJustEnded, runBestScore: finalRunScore };
}

export async function apiStep(context) {
  const { env, request } = context;
  const now = nowSec();
  const { tokenHash, player } = await authenticate(context, now);
  const body = await readJsonBody(request);

  const slotPubkey = typeof body.slotPubkey === 'string' ? body.slotPubkey.trim() : '';
  if (!isValidPubkey(slotPubkey)) throw new ApiError(400, 'That arcade cabinet address is not valid.');

  const slot = await env.DB.prepare('SELECT * FROM pool_slots WHERE state_pubkey = ?').bind(slotPubkey).first();
  if (!slot || slot.leased_by !== tokenHash) {
    throw new ApiError(409, 'This cabinet is not active on your session. Start a game first.');
  }

  const isMultiBatch = body.batches !== undefined;
  let rawBatches;
  if (isMultiBatch) {
    if (!Array.isArray(body.batches) || body.batches.length < 1 || body.batches.length > 5) {
      throw new ApiError(400, 'batches must contain 1 to 5 sub-batches.');
    }
    let totalFrames = 0;
    const validatedBatches = [];
    for (let bi = 0; bi < body.batches.length; bi++) {
      const batch = body.batches[bi];
      if (!Array.isArray(batch) || batch.length < 1 || batch.length > 16) {
        throw new ApiError(400, `batches[${bi}] must contain 1 to 16 moves.`);
      }
      totalFrames += batch.length;
      validatedBatches.push(batch.map((f, i) => validateFrame(f, i)));
    }
    if (totalFrames > 75) {
      throw new ApiError(400, 'batches must contain at most 75 moves in total.');
    }
    rawBatches = validatedBatches;
  } else {
    if (!Array.isArray(body.frames) || body.frames.length < 1 || body.frames.length > 16) {
      throw new ApiError(400, 'frames must contain 1 to 16 moves.');
    }
    rawBatches = [body.frames.map((f, i) => validateFrame(f, i))];
  }

  const config = requireArcadeConfig(env);
  const slotCartId = slot.cart_id === 'bit_hopper' ? 'bit_hopper' : 'tetris';
  const cartInfo = romForCart(config, slotCartId);
  const sponsor = await resolveSponsor(env, { requireSecret: true });

  let cuLimit = 1_400_000;
  if (body.cuLimit !== undefined && body.cuLimit !== null) {
    if (!Number.isInteger(body.cuLimit) || body.cuLimit < 50_000 || body.cuLimit > 1_400_000) {
      throw new ApiError(400, 'cuLimit must be an integer between 50000 and 1400000.');
    }
    cuLimit = body.cuLimit;
  }

  // Partial-allowance clamp for multi-batch steps: clamp to the active single bucket
  // (`chargeTxs` drains `tx_credits` first, then `free_txs_used`, never splitting one call across both).
  if (rawBatches.length > 1) {
    const creditsAvail = Math.max(0, Number(player.tx_credits || 0));
    const freeAvail = player.free_state === 1
      ? Math.max(0, FREE_ATTEMPT_MAX_TXS - Number(player.free_txs_used || 0))
      : 0;
    const bucketAvail = creditsAvail > 0 ? creditsAvail : freeAvail;
    if (bucketAvail > 0 && bucketAvail < rawBatches.length) {
      rawBatches = rawBatches.slice(0, bucketAvail);
    }
  }

  const txCount = rawBatches.length;
  const ipHash = await getIpHash(env, request);
  const charge = await chargeTxs(env.DB, tokenHash, txCount, now);
  if (!charge) {
    if (player.free_state === 1) {
      await env.DB.prepare(
        'UPDATE players SET free_state = 2, updated_at = ? WHERE token_hash = ? AND free_state = 1 AND free_txs_used >= ?'
      ).bind(now, tokenHash, FREE_ATTEMPT_MAX_TXS).run();
    }
    // Out of credits ends the run immediately: vacate the cabinet before returning 402.
    await releaseSlot(env.DB, slot.slot_id, tokenHash);
    const fresh = await getPlayer(env.DB, tokenHash);
    throw new ApiError(402, outOfCreditsMessage(player), {
      code: 'NEED_TOPUP',
      extra: {
        poolAvailable: await getPoolAvailable(env.DB),
        player: await buildPlayerView(env, fresh || player, { ipHash, now: nowSec() }),
      },
    });
  }

  const rpc = new SolanaRpc(config.rpcUrl);
  const batchIxArrays = rawBatches.map((b) => b.map((f) => stepFrameIx(
    config.programId, cartInfo.romPubkey, slotPubkey, f.joypadMask, f.maxInsns, f.renderPpu, sponsor.pubkey,
  )));
  let confirmedSigs;
  try {
    if (!isMultiBatch && !body.skipPreflight) {
      const sig = await rpc.sendAndConfirm(sponsor.kp, batchIxArrays[0], {
        cuLimit,
        commitment: 'processed',
        preflightCommitment: 'processed',
        timeoutMs: 25000,
      });
      confirmedSigs = [sig];
    } else {
      const res = await executeOrderedTxBatches(rpc, sponsor.kp, batchIxArrays, {
        cuLimit,
        skipPreflight: body.skipPreflight !== undefined ? Boolean(body.skipPreflight) : true,
        jitoBundleUrls: config.jitoBundleUrls,
        timeoutMs: 25000,
      });
      confirmedSigs = res.confirmedSigs;
    }
  } catch (err) {
    const errMsg = String(err && err.message ? err.message : err);
    console.error('step tx failed:', errMsg);
    const errNow = nowSec();
    const partialSigs = Array.isArray(err?.confirmedSigs) ? err.confirmedSigs : [];
    const unspent = txCount - partialSigs.length;
    await refundCharge(env.DB, tokenHash, { kind: charge.kind, amount: unspent }, errNow);
    if (partialSigs.length === 0) {
      await env.DB.prepare('UPDATE pool_slots SET lease_expires_at = ? WHERE slot_id = ? AND leased_by = ?')
        .bind(errNow + DEAD_TAB_TTL_SEC, slot.slot_id, tokenHash).run();
      const timedOut = err instanceof TxTimeoutError;
      const isCuOverflow = /ProgramFailedToComplete|Program failed to complete|exceeded CUs|ComputationalBudgetExceeded/i.test(errMsg);
      if (isCuOverflow) {
        throw new ApiError(422, 'That batch of moves was too large to run; your game allowance was not charged.', { code: 'CU_OVERFLOW' });
      }
      throw new ApiError(timedOut ? 504 : 502, timedOut
        ? 'Solana confirmation timed out; your game allowance was not charged.'
        : 'Solana transaction failed; your game allowance was not charged.');
    }
    // Some leading sub-batches confirmed: keep them and refund only the unexecuted ones.
    confirmedSigs = partialSigs;
    rawBatches = rawBatches.slice(0, partialSigs.length);
  }
  const signature = confirmedSigs[confirmedSigs.length - 1];

  let fetched;
  try {
    fetched = await fetchStateBase64(rpc, slotPubkey);
  } catch (err) {
    console.error('step state fetch failed:', err && err.message ? err.message : err);
    fetched = { acct: null, stateBase64: null };
  }
  if (!fetched.stateBase64) {
    await env.DB.prepare('UPDATE pool_slots SET lease_expires_at = ? WHERE slot_id = ? AND leased_by = ?')
      .bind(nowSec() + DEAD_TAB_TTL_SEC, slot.slot_id, tokenHash).run();
    throw new ApiError(502, 'Your move was saved, but the cabinet state could not be loaded. Try that move again.');
  }
  const stateBytes = fromBase64(fetched.stateBase64);
  if (stateBytes.length < COMPACT_STATE_SIZE) {
    throw new ApiError(502, 'The cabinet returned an invalid state. Try again.');
  }
  let fullState;
  try {
    fullState = stateBytes.length >= STATE_SIZE ? stateBytes : unpackStateBytes(stateBytes);
  } catch {
    throw new ApiError(502, 'The cabinet returned an invalid state. Try again.');
  }

  if (fetched.acct.owner !== config.programId) {
    throw new ApiError(502, 'The cabinet state does not belong to this arcade.');
  }
  const onchainRom = fullState.subarray(OFF_ROM_PUBKEY, OFF_ROM_PUBKEY + 32);
  let romNonZero = false;
  for (let i = 0; i < 32; i++) {
    if (onchainRom[i] !== 0) {
      romNonZero = true;
      break;
    }
  }
  if (romNonZero && b58encode(onchainRom) !== cartInfo.romPubkey) {
    throw new ApiError(502, 'This cabinet is running a different game than expected.');
  }

  const metrics = slotCartId === 'bit_hopper' ? parseHopperMetrics(fullState) : parseTetrisMetrics(fullState);
  const outcome = await recordGameOutcome(env, {
    slot, player, tokenHash, metrics, signature, now: nowSec(), cartId: slotCartId,
  });
  if (outcome.gameOver && typeof context.waitUntil === 'function' && env.DISABLE_PREWARM !== '1') {
    context.waitUntil(prewarmSlotToTitleScreen(env, { slotId: slot.slot_id, statePubkey: slot.state_pubkey }));
  }
  const framesCommitted = rawBatches.reduce((sum, b) => sum + b.length, 0);
  const tetris = {
    score: metrics.score,
    lines: metrics.lines,
    level: metrics.level,
    gameOver: outcome.gameOver,
    freeRunJustEnded: outcome.freeRunJustEnded,
    runBestScore: outcome.runBestScore,
  };

  const fresh = await getPlayer(env.DB, tokenHash);
  return jsonResponse({
    ok: true,
    cartId: slotCartId,
    signature,
    signatures: confirmedSigs,
    framesCommitted,
    stateBase64: fetched.stateBase64,
    tetris,
    poolAvailable: await getPoolAvailable(env.DB),
    player: await buildPlayerView(env, fresh, { ipHash, now: nowSec() }),
  });
}

// ---------------------------------------------------------------------------
// POST /api/release
// ---------------------------------------------------------------------------
export async function apiRelease(context) {
  const { env, request } = context;
  const now = nowSec();
  const authHeader = request.headers.get('authorization');
  let token = null;
  if (authHeader !== null) {
    token = getBearerToken(request);
  } else {
    // navigator.sendBeacon cannot set headers; accept the token from the JSON body instead.
    const body = await readJsonBody(request);
    const candidate = typeof body.playerToken === 'string' ? body.playerToken : '';
    if (TOKEN_RE.test(candidate)) token = candidate;
  }
  if (!token) {
    throw new ApiError(401, 'Your player session is missing or invalid. Reload the page and try again.');
  }
  const tokenHash = await sha256Hex(token);
  const leasedSlots = await env.DB.prepare('SELECT slot_id, state_pubkey FROM pool_slots WHERE leased_by = ?').bind(tokenHash).all();
  const res = await env.DB.prepare(
    `UPDATE pool_slots SET leased_by = NULL, cart_id = NULL, lease_expires_at = 0,
       in_game_seen = 0, run_best_score = 0, run_best_lines = 0, run_best_level = 0
     WHERE leased_by = ?`
  ).bind(tokenHash).run();
  if (typeof context.waitUntil === 'function' && env.DISABLE_PREWARM !== '1') {
    for (const row of leasedSlots.results || []) {
      context.waitUntil(prewarmSlotToTitleScreen(env, { slotId: row.slot_id, statePubkey: row.state_pubkey }));
    }
  }
  let player = await getPlayer(env.DB, tokenHash);
  if (!player) {
    await env.DB
      .prepare('INSERT OR IGNORE INTO players (token_hash, created_at, updated_at) VALUES (?, ?, ?)')
      .bind(tokenHash, now, now)
      .run();
    player = await getPlayer(env.DB, tokenHash);
  }
  if (!player) throw new ApiError(500, 'Could not initialize player record.');
  const ipHash = await getIpHash(env, request);
  return jsonResponse({
    ok: true,
    released: changesOf(res) > 0,
    poolAvailable: await getPoolAvailable(env.DB),
    player: await buildPlayerView(env, player, { ipHash, now: nowSec() }),
  });
}

// ---------------------------------------------------------------------------
// GET /api/leaderboard
// ---------------------------------------------------------------------------
export async function apiLeaderboard(context) {
  const { env } = context;
  const sponsor = await resolveSponsor(env);
  const url = new URL(context.request.url);
  const gameParam = url.searchParams.get('game');
  if (gameParam !== null && gameParam !== '' && gameParam !== 'tetris' && gameParam !== 'bit_hopper') {
    throw new ApiError(400, "Choose a game leaderboard: 'tetris' or 'bit_hopper'.");
  }
  const game = gameParam === 'bit_hopper' ? 'bit_hopper' : 'tetris';
  const rows = game === 'bit_hopper'
    ? await withGameScoresSchema(env.DB, () => env.DB.prepare(
      `SELECT p.sender_wallet, p.display_name, g.best_score, g.best_lines, g.best_level, g.best_tx_sig, g.best_state_pubkey, g.updated_at
       FROM player_game_scores g
       LEFT JOIN players p ON p.token_hash = g.token_hash
       WHERE g.cart_id = 'bit_hopper' AND g.best_score > 0
       ORDER BY g.best_score DESC, g.updated_at ASC
       LIMIT 50`
    ).all())
    : await env.DB.prepare(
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

  return jsonResponse({ ok: true, game, sponsorPubkey: sponsor.pubkey, entries });
}
