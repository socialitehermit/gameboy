-- Additive per-game leaderboard table for multi-game Mainnet arcade (Tetris + GrokBoy Bit Hopper).
-- Existing `players.best_score` remains updated for Tetris so existing queries and tests stay 100% compatible.

CREATE TABLE IF NOT EXISTS player_game_scores (
  token_hash TEXT NOT NULL,
  cart_id TEXT NOT NULL,
  best_score INTEGER NOT NULL DEFAULT 0,
  best_lines INTEGER NOT NULL DEFAULT 0,
  best_level INTEGER NOT NULL DEFAULT 0,
  best_tx_sig TEXT,
  best_state_pubkey TEXT,
  updated_at INTEGER NOT NULL,
  PRIMARY KEY (token_hash, cart_id)
);

CREATE INDEX IF NOT EXISTS idx_game_scores_lb
  ON player_game_scores(cart_id, best_score DESC, updated_at ASC);
