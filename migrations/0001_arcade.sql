-- D1 schema for the Chromatic sponsored Mainnet arcade.
-- Apply with: wrangler d1 execute gameboy-arcade --remote --file=migrations/0001_arcade.sql

CREATE TABLE IF NOT EXISTS players (
  token_hash TEXT PRIMARY KEY,                -- SHA-256 hex of the bearer playerToken (raw tokens never stored)
  sender_wallet TEXT UNIQUE,                  -- Base58 Solana sending address (NULL until registered)
  display_name TEXT,                          -- sanitized 1..16 printable chars (NULL until set)
  wallet_registered_at INTEGER,               -- unix seconds; deposits before this - 60s are ignored
  free_state INTEGER NOT NULL DEFAULT 0,      -- 0 = unused, 1 = active free run, 2 = free run completed
  free_txs_used INTEGER NOT NULL DEFAULT 0,
  tx_credits INTEGER NOT NULL DEFAULT 0,
  lamports_deposited INTEGER NOT NULL DEFAULT 0,
  lamports_remainder INTEGER NOT NULL DEFAULT 0, -- sub-5000 lamport carry so no deposit dust is lost
  best_score INTEGER NOT NULL DEFAULT 0,
  best_lines INTEGER NOT NULL DEFAULT 0,
  best_level INTEGER NOT NULL DEFAULT 0,
  best_tx_sig TEXT,
  best_state_pubkey TEXT,
  created_at INTEGER NOT NULL,
  updated_at INTEGER NOT NULL
);

CREATE TABLE IF NOT EXISTS ip_free_claims (
  ip_hash TEXT PRIMARY KEY,                   -- SHA-256 of client IP + salt
  claimed_at INTEGER NOT NULL
);

CREATE TABLE IF NOT EXISTS credited_deposits (
  tx_sig TEXT PRIMARY KEY,                    -- UNIQUE guard against double-crediting a deposit
  token_hash TEXT NOT NULL,
  sender_wallet TEXT NOT NULL,
  lamports INTEGER NOT NULL,
  credits_added INTEGER NOT NULL,
  credited_at INTEGER NOT NULL
);

CREATE TABLE IF NOT EXISTS pool_slots (
  slot_id INTEGER PRIMARY KEY,
  state_pubkey TEXT NOT NULL UNIQUE,
  leased_by TEXT,                             -- players.token_hash of the active lease
  cart_id TEXT,
  lease_expires_at INTEGER NOT NULL DEFAULT 0,
  in_game_seen INTEGER NOT NULL DEFAULT 0,
  run_best_score INTEGER NOT NULL DEFAULT 0,
  run_best_lines INTEGER NOT NULL DEFAULT 0,
  run_best_level INTEGER NOT NULL DEFAULT 0,
  last_tx_sig TEXT
);

-- Public leaderboard reads players directly (single source of truth, no desync).
CREATE INDEX IF NOT EXISTS idx_players_score ON players(best_score DESC, updated_at ASC);

-- Lease sweep / pool availability lookups.
CREATE INDEX IF NOT EXISTS idx_pool_slots_lease ON pool_slots(lease_expires_at);

-- Deposit lookups by sender wallet (audit / debugging).
CREATE INDEX IF NOT EXISTS idx_credited_deposits_wallet ON credited_deposits(sender_wallet);
