// Proves RPC error handling and adaptive Tetris on-chain batching against real ROM frames.
// Plain Node, no dependencies. Run: node tests/test_onchain_batching.mjs
import { readFileSync, existsSync, readdirSync, statSync } from 'node:fs';
import { fileURLToPath } from 'node:url';
import { dirname, resolve } from 'node:path';
import { SolanaRpc, parseStateAccount, renderFbToRgba, STATE_SIZE } from '../docs/solana_gb.js';
import {
  GameBoy, COMPACT_STATE_SIZE, OFF_FB, FB_SIZE,
  packCompactState, unpackStateBytes, renderPpuInPlace,
  BTN_A, BTN_UP, BTN_DOWN, BTN_LEFT, BTN_RIGHT, BTN_START,
} from '../docs/gb.js';

const here = dirname(fileURLToPath(import.meta.url));
const romPath = resolve(here, '../docs/roms/gb_tetris.gb');
const rom = readFileSync(romPath);

let passed = 0;
function assert(cond, msg) {
  if (!cond) throw new Error(`ASSERT FAILED: ${msg}`);
  passed++;
}

const originalFetch = globalThis.fetch;
try {
  // (a) -32002 simulation failure is deterministic: no retry, data.err surfaced in message.
  {
    let calls = 0;
    let lastBody = null;
    globalThis.fetch = async (url, init) => {
      calls++;
      lastBody = JSON.parse(init.body);
      return {
        ok: true,
        status: 200,
        async json() {
          return {
            jsonrpc: '2.0',
            id: lastBody.id,
            error: {
              code: -32002,
              message: 'Transaction simulation failed: Error processing Instruction 1: Program failed to complete',
              data: { err: { InstructionError: [1, 'ProgramFailedToComplete'] } },
            },
          };
        },
      };
    };
    const rpc = new SolanaRpc('https://rpc.example.invalid');
    let caught = null;
    try {
      await rpc.call('sendTransaction', ['AAAA', { encoding: 'base64' }]);
    } catch (err) {
      caught = err;
    }
    assert(caught instanceof Error, '-32002 must reject');
    assert(calls === 1, `-32002 must not retry: fetch called ${calls} times, expected 1`);
    assert(caught.rpcCode === -32002, `rpcCode ${caught.rpcCode} !== -32002`);
    assert(caught.message.includes('ProgramFailedToComplete'), `message missing ProgramFailedToComplete: ${caught.message}`);
    assert(caught.message.includes('Error processing Instruction 1'), `message missing base error: ${caught.message}`);
    assert(caught.message.includes('InstructionError'), `message missing serialized data.err: ${caught.message}`);
    assert(lastBody.method === 'sendTransaction', `method ${lastBody.method} !== sendTransaction`);
  }

  // (a) HTTP 503 is transient: still retried across all 3 attempts.
  {
    let calls = 0;
    globalThis.fetch = async () => {
      calls++;
      return { ok: false, status: 503, async json() { throw new Error('unreachable'); } };
    };
    const rpc = new SolanaRpc('https://rpc.example.invalid');
    let caught = null;
    try {
      await rpc.call('getBalance', ['11111111111111111111111111111111']);
    } catch (err) {
      caught = err;
    }
    assert(caught instanceof Error, 'HTTP 503 must reject');
    assert(calls === 3, `HTTP 503 must retry 3 times: fetch called ${calls} times, expected 3`);
    assert(caught.message.includes('RPC HTTP 503'), `unexpected error message: ${caught.message}`);
  }
} finally {
  globalThis.fetch = originalFetch;
}

// (b) parseStateAccount exposes lastInsns (buf[72..75]) and haltFf (buf[76]) on real Tetris frames.
{
  const gb = new GameBoy(rom);
  assert(gb.init() === 0, 'Tetris ROM init failed');

  const heavy = (() => {
    assert(gb.stepFrame(0, 17000, 1) === 0, 'frame 1 stepFrame failed');
    return parseStateAccount(gb.state);
  })();
  assert(heavy.raw.length === STATE_SIZE, `state length ${heavy.raw.length} !== ${STATE_SIZE}`);
  assert(heavy.frameCount === 1, `frame 1 frameCount=${heavy.frameCount}`);
  assert(heavy.lastInsns === 17000, `heavy VRAM-clear frame 1 lastInsns=${heavy.lastInsns}, expected 17000`);
  assert(heavy.haltFf === 0, `heavy VRAM-clear frame 1 haltFf=${heavy.haltFf}, expected 0`);

  // Steady title-screen frames after boot finish early via VBlank ISR RETI.
  const steady = [];
  for (let i = 2; i <= 15; i++) {
    assert(gb.stepFrame(0, 17000, 1) === 0, `frame ${i} stepFrame failed`);
    steady.push(parseStateAccount(gb.state));
  }
  const titleFrames = steady.filter((st) => st.frameCount >= 6);
  assert(titleFrames.length >= 10, `expected >=10 steady title frames, got ${titleFrames.length}`);
  for (const st of titleFrames) {
    assert(
      st.lastInsns < 17000 - 80,
      `steady frame ${st.frameCount} lastInsns=${st.lastInsns}, expected < ${17000 - 80}`,
    );
    assert(st.haltFf === 0, `steady frame ${st.frameCount} haltFf=${st.haltFf}, expected 0`);
  }
  // The adaptive ramp-up predicate separates heavy frame 1 from every steady frame.
  const isLight = (st, maxInsns = 17000) => st.haltFf === 1 || st.lastInsns < maxInsns - 80;
  assert(!isLight(heavy), 'heavy frame 1 must not match light-frame predicate');
  assert(titleFrames.every((st) => isLight(st)), 'steady title frames must match light-frame predicate');

  // haltFf offset accuracy: buf[76] == 1 and lastInsns bytes 72..75 decode accurately.
  const crafted = gb.state.slice();
  new DataView(crafted.buffer).setUint32(72, 4321, true);
  crafted[76] = 1;
  assert(crafted[77] === 1, `crafted state initialized byte at 77=${crafted[77]}`);
  const parsed = parseStateAccount(crafted);
  assert(parsed.lastInsns === 4321, `crafted lastInsns=${parsed.lastInsns}, expected 4321`);
  assert(parsed.haltFf === 1, `crafted haltFf=${parsed.haltFf}, expected 1`);
  assert(parsed.initialized === 1, `crafted initialized=${parsed.initialized}, expected 1`);
}

// (d) Compact 8,192 B Zero-RLE StateAcct: round-trip + local PPU render pixel-exactness.
{
  const verifyCompactRoundTrip = (label, gb) => {
    const orig = gb.state;
    const packed = packCompactState(orig, COMPACT_STATE_SIZE);
    assert(packed.length === COMPACT_STATE_SIZE, `${label}: packed length ${packed.length} !== ${COMPACT_STATE_SIZE}`);
    for (let i = 0; i < 128; i++) {
      if (packed[i] !== orig[i]) throw new Error(`ASSERT FAILED: ${label}: header byte ${i} changed by packCompactState`);
    }
    let origFbNz = 0;
    for (let i = OFF_FB; i < OFF_FB + FB_SIZE; i++) if (orig[i] !== 0) origFbNz++;
    assert(origFbNz > 0, `${label}: original framebuffer is blank, PPU check would be vacuous`);

    const unpacked = unpackStateBytes(packed);
    assert(unpacked instanceof Uint8Array && unpacked.length === STATE_SIZE, `${label}: unpacked length ${unpacked.length}`);
    assert(unpacked.wasCompact === true, `${label}: wasCompact must be true`);
    let fbNonZeroBeforeRender = 0;
    for (let i = OFF_FB; i < OFF_FB + FB_SIZE; i++) if (unpacked[i] !== 0) fbNonZeroBeforeRender++;
    assert(fbNonZeroBeforeRender === 0, `${label}: compact RLE must omit OFF_FB (${fbNonZeroBeforeRender} nonzero bytes)`);

    renderPpuInPlace(unpacked);
    let diffs = 0;
    let firstDiff = -1;
    for (let i = 0; i < STATE_SIZE; i++) {
      if (unpacked[i] !== orig[i]) {
        diffs++;
        if (firstDiff === -1) firstDiff = i;
      }
    }
    assert(diffs === 0, `${label}: ${diffs}/${STATE_SIZE} byte diffs vs original after renderPpuInPlace (first at ${firstDiff})`);

    // parseStateAccount auto-unpacks compact states and renders the DMG framebuffer locally.
    const parsed = parseStateAccount(packed);
    assert(parsed.raw.length === STATE_SIZE && parsed.compact === true, `${label}: parseStateAccount compact unpack failed`);
    assert(Buffer.compare(Buffer.from(parsed.fb), Buffer.from(orig.subarray(OFF_FB, OFF_FB + FB_SIZE))) === 0, `${label}: parseStateAccount fb not pixel-exact`);
    assert(parsed.frameCount === Number(new DataView(orig.buffer, orig.byteOffset, orig.byteLength).getBigUint64(48, true)), `${label}: parseStateAccount frameCount mismatch`);
    assert(parsed.totalInsns === Number(new DataView(orig.buffer, orig.byteOffset, orig.byteLength).getBigUint64(56, true)), `${label}: parseStateAccount totalInsns mismatch`);
  };

  // gb_tetris.gb: title screen rendered after boot (non-blank framebuffer).
  const tetris = new GameBoy(rom);
  assert(tetris.init() === 0, 'compact tetris init failed');
  for (let i = 0; i < 15; i++) assert(tetris.stepFrame(0, 17000, 1) === 0, `compact tetris frame ${i + 1} failed`);
  verifyCompactRoundTrip('gb_tetris', tetris);

  // signer_multi4.gb: boot -> A -> keyless passphrase prompt (status 0x51).
  const signerRom = readFileSync(resolve(here, '../docs/roms/signer_multi4.gb'));
  const signer = new GameBoy(signerRom);
  assert(signer.init() === 0, 'compact signer init failed');
  assert(signer.stepFrame(0, 25000, 1) === 0, 'compact signer boot failed');
  assert(signer.stepFrame(BTN_A, 20000, 1) === 0, 'compact signer A failed');
  assert(signer.stepFrame(0, 5000, 1) === 0, 'compact signer release failed');
  for (const bit of [BTN_UP, BTN_DOWN, BTN_LEFT, BTN_RIGHT]) {
    assert(signer.stepFrame(bit, 20000, 1) === 0, 'compact signer passphrase step failed');
    if (signer.state[8320] !== 0x51) assert(signer.stepFrame(0, 5000, 1) === 0, 'compact signer passphrase release failed');
  }
  assert(signer.state[8320] === 0x51, `compact signer status 0x${signer.state[8320].toString(16)} !== 0x51`);
  verifyCompactRoundTrip('signer_multi4', signer);
}

// (c) Sponsored Mainnet arcade pure helpers: player token, API headers, labels,
// frame batches, sign bursts, recovery message, and top-up constants.
{
  const appSource = readFileSync(resolve(here, '../docs/app.js'), 'utf8');
  const start = appSource.indexOf('// ARCADE_PURE_HELPERS_START');
  const end = appSource.indexOf('// ARCADE_PURE_HELPERS_END');
  assert(start !== -1 && end > start, 'arcade pure helper markers present in docs/app.js');
  const block = appSource.slice(appSource.indexOf('\n', start) + 1, end);
  const helpers = new Function(
    `${block}\nreturn { ARCADE_STORAGE_TOKEN_KEY, ARCADE_SPONSOR_PUBKEY, ARCADE_NAME_STORAGE_KEY, ARCADE_NAME_MAX, ARCADE_NAME_REQUIRED_MSG, ARCADE_COMPETE_NAME, MAX_TRANSIENT_STEP_RETRIES, ARCADE_MAX_BATCHES_PER_STEP, ARCADE_SUBTX_CU_BUDGET, ARCADE_TARGET_FPS, ARCADE_MAX_UNCONFIRMED_FRAMES, arcadeTokenFromStorage, arcadeApiHeaders, arcadeCleanName, arcadeNameValid, arcadeGamesFromCredits, arcadeAllowanceLabel, arcadeCabinetLabel, arcadeBestLabel, arcadeLevelNum, arcadeTopupSummary, arcadeViewFromLocation, isArcadeGameView, arcadeInputLabel, arcadeRecoverMessage, arcadeTopupLamports, arcadeNeedsTopup, isTransientArcadeStepStatus, arcadeStepRetryDelayMs, buildArcadeFrameBatch, isArcadeStaticMenuFfe1, isArcadeGameOverFfe1, decodeLocalTetrisMetrics, decodeLocalHopperMetrics, estimateArcadeFrameCu, packArcadeFrameBatches, arcadeStateCoreMatches };`,
  )();
  assert(helpers.ARCADE_STORAGE_TOKEN_KEY === 'leangb_arcade_token_v1', 'arcade token storage key');
  assert(helpers.ARCADE_SPONSOR_PUBKEY === 'Competes2zprAMzXTGK5m8UG7pC9Cx5pGUJTfHgUNhcA', 'sponsor pubkey');
  assert(helpers.ARCADE_NAME_STORAGE_KEY === 'leangb_player_name_v1', 'player name storage key');
  assert(helpers.ARCADE_NAME_MAX === 16, 'name max length 16');
  assert(helpers.ARCADE_NAME_REQUIRED_MSG === 'Enter your leaderboard name first so your score can be recorded.', 'name-required message');
  assert(helpers.ARCADE_COMPETE_NAME === 'Compete…', 'short wallet label is Compete…');

  // View switch: default Signatures; #tetris hash or ?view=tetris opens Tetris directly.
  assert(helpers.arcadeViewFromLocation('', '') === 'signatures', 'default view is signatures');
  assert(helpers.arcadeViewFromLocation('#signatures', '') === 'signatures', 'hash #signatures stays signatures');
  assert(helpers.arcadeViewFromLocation('#tetris', '') === 'tetris', 'hash #tetris opens tetris');
  assert(helpers.arcadeViewFromLocation('', '?view=tetris') === 'tetris', '?view=tetris opens tetris');
  assert(helpers.arcadeViewFromLocation('#TETRIS', '') === 'tetris', 'view hash is case-insensitive');
  assert(helpers.arcadeViewFromLocation('', '?view=signatures') === 'signatures', '?view=signatures stays signatures');
  // Bit Hopper view switch: #hopper / #bit_hopper / #bithopper / ?view=bit_hopper / ?view=hopper.
  assert(helpers.arcadeViewFromLocation('#hopper', '') === 'bit_hopper', 'hash #hopper opens bit_hopper');
  assert(helpers.arcadeViewFromLocation('#bit_hopper', '') === 'bit_hopper', 'hash #bit_hopper opens bit_hopper');
  assert(helpers.arcadeViewFromLocation('#bithopper', '') === 'bit_hopper', 'hash #bithopper opens bit_hopper');
  assert(helpers.arcadeViewFromLocation('', '?view=bit_hopper') === 'bit_hopper', '?view=bit_hopper opens bit_hopper');
  assert(helpers.arcadeViewFromLocation('', '?view=hopper') === 'bit_hopper', '?view=hopper opens bit_hopper');
  assert(helpers.arcadeViewFromLocation('#hopper', '') === 'bit_hopper' && helpers.isArcadeGameView('bit_hopper') === true, 'Bit Hopper is an arcade game view');
  assert(helpers.isArcadeGameView('tetris') === true && helpers.isArcadeGameView('signatures') === false, 'isArcadeGameView classification');

  // Leaderboard name required: trim, 1..16 chars, control chars stripped.
  assert(helpers.arcadeCleanName('  Ada  ') === 'Ada', 'name trims whitespace');
  assert(helpers.arcadeCleanName('   ') === '', 'blank name cleans to empty');
  assert(helpers.arcadeNameValid('') === false, 'empty name invalid');
  assert(helpers.arcadeNameValid('   ') === false, 'whitespace name invalid');
  assert(helpers.arcadeNameValid('A') === true, '1-char name valid');
  const sixteen = 'abcdefghijklmnop';
  assert(helpers.arcadeCleanName(`${sixteen}xyz`) === sixteen, 'name capped at 16 chars');
  assert(helpers.arcadeNameValid(`${sixteen}xyz`) === true, 'over-long name trims to 16 and is valid');
  assert(helpers.arcadeCleanName('a\u0007b') === 'ab', 'control chars stripped from name');

  // Human game units: 100 credits ≈ 1 game, 0.01 SOL (2,000 credits) ≈ 20 games.
  assert(helpers.arcadeGamesFromCredits(0) === 0, 'zero credits -> 0 games');
  assert(helpers.arcadeGamesFromCredits(50) === 1, 'partial credits round up to 1 game');
  assert(helpers.arcadeGamesFromCredits(100) === 1, '100 credits -> 1 game');
  assert(helpers.arcadeGamesFromCredits(2000) === 20, '2,000 credits -> 20 games');
  assert(helpers.arcadeGamesFromCredits(undefined) === 0, 'missing credits -> 0 games');
  assert(helpers.arcadeAllowanceLabel({ freeState: 0, txCredits: 0 }) === '1 free game', 'allowance free unused');
  assert(helpers.arcadeAllowanceLabel({ freeState: 1, txCredits: 0 }) === '1 free game', 'allowance free active');
  assert(helpers.arcadeAllowanceLabel({ freeState: 2, txCredits: 2000 }) === '20 games left', 'allowance paid credits');
  assert(helpers.arcadeAllowanceLabel({ freeState: 2, txCredits: 100 }) === '1 game left', 'allowance one paid game');
  assert(helpers.arcadeAllowanceLabel({ freeState: 2, txCredits: 0 }) === 'Free game used', 'allowance exhausted');
  assert(helpers.arcadeAllowanceLabel(null) === 'Add games to play', 'allowance missing player');

  // Cabinet availability + personal best labels.
  assert(helpers.arcadeCabinetLabel(5, 5) === '5 / 5 cabinets open', 'cabinets all open');
  assert(helpers.arcadeCabinetLabel(3, 5) === '3 / 5 cabinets open', 'cabinets partial');
  assert(helpers.arcadeCabinetLabel(0, 5) === '0 / 5 cabinets open', 'cabinets none open');
  assert(helpers.arcadeCabinetLabel(4) === '4 / 5 cabinets open', 'cabinet label defaults total to 5');
  assert(helpers.arcadeBestLabel(1240) === 'Best: 1,240', 'best score label');
  assert(helpers.arcadeBestLabel(0) === '', 'best score hidden at zero');
  assert(helpers.arcadeLevelNum(0) === 0, 'Game Boy Tetris Level 0 preserved (not coerced to 1)');
  assert(helpers.arcadeLevelNum(9) === 9, 'Game Boy Tetris Level 9 preserved');
  assert(helpers.arcadeLevelNum(undefined) === 0, 'missing level defaults to 0');

  // Human top-up copy (games, never raw tx counts).
  assert(helpers.arcadeTopupSummary() === 'Add more games (0.01 SOL ≈ 20 games)', 'top-up summary copy');

  // playerToken: 64-char hex from crypto.getRandomValues, persisted and reused.
  const store = new Map();
  const storage = {
    getItem: (k) => (store.has(k) ? store.get(k) : null),
    setItem: (k, v) => { store.set(k, v); },
  };
  let draws = 0;
  const fakeCrypto = {
    getRandomValues(arr) {
      draws++;
      for (let i = 0; i < arr.length; i++) arr[i] = i;
      return arr;
    },
  };
  const token = helpers.arcadeTokenFromStorage(storage, fakeCrypto);
  assert(/^[0-9a-f]{64}$/.test(token), `token must be 64 hex chars: ${token}`);
  assert(token === '000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f', `token hex mismatch: ${token}`);
  assert(store.get('leangb_arcade_token_v1') === token, 'token persisted under leangb_arcade_token_v1');
  assert(helpers.arcadeTokenFromStorage(storage, fakeCrypto) === token && draws === 1, 'stored token reused without regenerating');
  storage.setItem('leangb_arcade_token_v1', 'not-hex');
  assert(helpers.arcadeTokenFromStorage(storage, fakeCrypto) === token && draws === 2, 'invalid stored token is replaced');

  const headers = helpers.arcadeApiHeaders(token);
  assert(headers.Authorization === `Bearer ${token}`, 'Authorization Bearer header');
  assert(headers['Content-Type'] === 'application/json', 'Content-Type json header');

  // Recovery message, top-up amount (0.01 SOL), NEED_TOPUP detection.
  assert(helpers.arcadeRecoverMessage('WalletA', 1700000000) === 'gameboy.hrmt.cc recover WalletA 1700000000', 'recovery message format');
  assert(helpers.arcadeTopupLamports(5000) === 10_000_000, '0.01 SOL = 5000 lamports/credit * 2000');
  assert(helpers.arcadeTopupLamports(undefined) === 10_000_000, 'default top-up lamports');
  assert(helpers.arcadeNeedsTopup(402, { ok: false, code: 'NEED_TOPUP' }) === true, '402 NEED_TOPUP detected');
  assert(helpers.arcadeNeedsTopup(200, { ok: true }) === false, '200 not top-up');

  // Transient RPC/network blip classification, bounded retry cap, and linear backoff.
  assert(helpers.MAX_TRANSIENT_STEP_RETRIES === 3, 'transient step retry cap is 3');
  for (const status of [0, 429, 500, 502, 503, 504]) {
    assert(helpers.isTransientArcadeStepStatus(status) === true, `HTTP ${status} must be transient`);
  }
  for (const status of [200, 400, 401, 402, 409, 422]) {
    assert(helpers.isTransientArcadeStepStatus(status) === false, `HTTP ${status} must be deterministic`);
  }
  assert(helpers.arcadeStepRetryDelayMs(1) === 350, 'retry delay attempt 1 = 350ms');
  assert(helpers.arcadeStepRetryDelayMs(2) === 700, 'retry delay attempt 2 = 700ms');
  assert(helpers.arcadeStepRetryDelayMs(3) === 1050, 'retry delay attempt 3 = 1050ms');
  assert(helpers.arcadeStepRetryDelayMs(4) === 1050, 'retry delay caps at 1050ms');

  // app.js wires bounded transient retries into the live game loop.
  assert(appSource.includes("arcadeApi('step'") && appSource.includes('Network error during move.'), 'arcadeStep catches network errors');
  assert(appSource.includes('isTransientArcadeStepStatus(res.status)'), 'game loop classifies transient step status');
  assert(appSource.includes('transientFailures') && appSource.includes('transientFailures = 0;'), 'game loop tracks and resets transient failures');
  assert(appSource.includes('const sentTap = tapGameMask;') && appSource.includes('tapGameMask = 0;'), 'local ticker consumes queued tap once');
  assert(appSource.includes('arcadePendingFrames = [...inFlight, ...arcadePendingFrames];'), 'transient and CU retries restore in-flight frames');
  assert(appSource.includes('autoSkipCreditsPending && arcadeLastFrameCount === 255'), 'Frame-255 credits skip handled in local ticker');
  assert(appSource.includes('arcadeStep({ slotPubkey, cuLimit: txCuLimit, batches: packed.batches, skipPreflight: true })'), 'multi-batch commit posts batches with skipPreflight');
  assert(appSource.includes('arcadeLocalGb') && appSource.includes('startArcadeLocalTicker') && appSource.includes('runArcadeCommitLoop'), 'real-time local ticker and commit loop wired');
  assert(appSource.includes('isArcadeStaticMenuFfe1(curFfe1)') && appSource.includes('ARCADE_MAX_UNCONFIRMED_FRAMES'), 'static-menu idle saver and backpressure guard wired');
  assert(appSource.includes('Confirming final score on Solana…'), 'final score confirmation message present');
  assert(appSource.includes('freeMaxTxs: 360'), 'free game allowance default is 360 txs');
  assert(!appSource.includes('runArcadeGameLoop') && !appSource.includes('bootedEarly'), 'superseded lockstep loop deleted');

  // Frame batching: 1..14 frames, renderPpu only on the final frame.
  const batch = helpers.buildArcadeFrameBatch({ joypadMask: 0x15, framesPerTx: 14, maxInsns: 17000 });
  assert(batch.length === 14, `frame batch length ${batch.length}`);
  assert(batch.every((f) => f.joypadMask === 0x15 && f.maxInsns === 17000), 'frame batch preserves mask/maxInsns');
  assert(batch.slice(0, -1).every((f) => f.renderPpu === 0) && batch[13].renderPpu === 1, 'renderPpu only on final frame');
  assert(helpers.buildArcadeFrameBatch({ framesPerTx: 0 }).length === 1, 'minimum 1 frame per request');

  // Real-time 56 FPS constants and static-menu / game-over classifiers.
  assert(helpers.ARCADE_MAX_BATCHES_PER_STEP === 5, 'max batches per step = 5');
  assert(helpers.ARCADE_SUBTX_CU_BUDGET === 1_250_000, 'sub-tx CU budget = 1,250,000');
  assert(helpers.ARCADE_TARGET_FPS === 56, 'target FPS = 56');
  assert(helpers.ARCADE_MAX_UNCONFIRMED_FRAMES === 105, 'max unconfirmed frames = 105');
  for (const f of [0x07, 0x35, 0x0e, 0x11]) assert(helpers.isArcadeStaticMenuFfe1(f) === true, `0x${f.toString(16)} is static menu`);
  for (const f of [0x00, 0x06, 0x08, 0x0a, 0x10, 0x25, 0x04, 0x22]) assert(helpers.isArcadeStaticMenuFfe1(f) === false, `0x${f.toString(16)} is not static menu`);
  for (const f of [0x04, 0x05, 0x15, 0x16, 0x22]) assert(helpers.isArcadeGameOverFfe1(f) === true, `0x${f.toString(16)} is game over`);
  for (const f of [0x00, 0x07, 0x25, 0x35]) assert(helpers.isArcadeGameOverFfe1(f) === false, `0x${f.toString(16)} is not game over`);

  // Per-frame CU prediction: heavy VRAM-clear (350k -> 3/sub-tx), copyright (89k -> 14/sub-tx), gameplay (175k -> 7/sub-tx).
  assert(helpers.estimateArcadeFrameCu({ lastInsns: 17000, haltFf: 0, ffe1: 0, maxInsns: 17000 }) === 350_000, 'heavy VRAM-clear frame 350k CU');
  assert(helpers.estimateArcadeFrameCu({ lastInsns: 16920, haltFf: 0, ffe1: 0x25, maxInsns: 17000 }) === 350_000, 'heavy frame classification wins');
  assert(helpers.estimateArcadeFrameCu({ lastInsns: 16608, haltFf: 0, ffe1: 0x25, maxInsns: 17000 }) === 89_000, 'copyright frame 89k CU');
  assert(helpers.estimateArcadeFrameCu({ lastInsns: 16608, haltFf: 0, ffe1: 0, maxInsns: 17000 }) === 175_000, 'active gameplay frame 175k CU');
  assert(helpers.estimateArcadeFrameCu({ lastInsns: 17000, haltFf: 1, ffe1: 0x25, maxInsns: 17000 }) === 89_000, 'HALT frame classifies by ffe1');
  assert(3 * 350_000 <= helpers.ARCADE_SUBTX_CU_BUDGET && 4 * 350_000 > helpers.ARCADE_SUBTX_CU_BUDGET, 'heavy frames max 3 per sub-tx');
  assert(14 * 89_000 <= helpers.ARCADE_SUBTX_CU_BUDGET && 15 * 89_000 > helpers.ARCADE_SUBTX_CU_BUDGET, 'copyright frames max 14 per sub-tx');
  assert(7 * 175_000 <= helpers.ARCADE_SUBTX_CU_BUDGET && 8 * 175_000 > helpers.ARCADE_SUBTX_CU_BUDGET, 'gameplay frames max 7 per sub-tx');
  // Exact realInsns estimator prevents disguised VBlank-skipped transition frames (e.g. f=281 14,992 insns = 486k CU, f=310 13,441 insns = 423k CU) from overflowing 1.4M CU.
  assert(helpers.estimateArcadeFrameCu({ realInsns: 359, ffe1: 0x25 }) === 88_616, 'realInsns copyright frame CU');
  assert(helpers.estimateArcadeFrameCu({ realInsns: 14992, lastInsns: 16608, ffe1: 0x0e }) === 571_776, 'disguised heavy transition frame f=281 >= 486k CU');
  assert(helpers.estimateArcadeFrameCu({ realInsns: 13441, lastInsns: 16608, ffe1: 0x00 }) === 528_348, 'disguised playfield-init frame f=310 >= 423k CU');
  assert(helpers.estimateArcadeFrameCu({ realInsns: 1246, lastInsns: 16608, ffe1: 0x00 }) === 186_888, 'steady gameplay frame realInsns CU');

  // Multi-batch packer: 35 gameplay frames -> 5 sub-txs of 7, ordered masks, renderPpu on each last frame.
  const gameplayQueue = [];
  for (let i = 0; i < 35; i++) {
    const mask = i % 5 === 0 ? 0x02 : (i % 7 === 0 ? 0x10 : 0x00);
    gameplayQueue.push({ frameCount: i + 1, joypadMask: mask, maxInsns: 17000, estCu: 175_000 });
  }
  const packed35 = helpers.packArcadeFrameBatches(gameplayQueue);
  assert(packed35.count === 35, `packed35 count ${packed35.count} !== 35`);
  assert(packed35.batches.length === 5, `packed35 batch count ${packed35.batches.length} !== 5`);
  assert(packed35.batchMasks.length === 5, `packed35 mask count ${packed35.batchMasks.length} !== 5`);
  for (let b = 0; b < packed35.batches.length; b++) {
    const bFrames = packed35.batches[b];
    assert(bFrames.length === 7, `batch ${b} length ${bFrames.length} !== 7`);
    assert(bFrames.every((f) => f.maxInsns === 17000 && f.joypadMask === (f.joypadMask & 0xff)), `batch ${b} preserves maxInsns/mask`);
    assert(bFrames.slice(0, -1).every((f) => f.renderPpu === 0) && bFrames[bFrames.length - 1].renderPpu === 1, `batch ${b} renderPpu boundary`);
    let expectedMask = 0;
    for (let i = 0; i < 7; i++) expectedMask |= gameplayQueue[b * 7 + i].joypadMask;
    assert(packed35.batchMasks[b] === expectedMask, `batch ${b} mask ${packed35.batchMasks[b]} !== ${expectedMask}`);
    assert(bFrames.length * 175_000 <= helpers.ARCADE_SUBTX_CU_BUDGET, `batch ${b} CU exceeds budget`);
  }
  const queue36 = gameplayQueue.concat([{ frameCount: 36, joypadMask: 0x80, maxInsns: 17000, estCu: 175_000 }]);
  const packed36 = helpers.packArcadeFrameBatches(queue36);
  assert(packed36.count === 35 && packed36.batches.length === 5, 'packer caps at 5 batches / 35 frames');
  assert(!packed36.batches.flat().some((f) => f.joypadMask === 0x80), 'frames past the 5-batch cap are left queued');

  // 14 copyright frames fit one sub-tx; maxFramesPerBatch splits when requested.
  const copyrightQueue = Array.from({ length: 14 }, (_, i) => ({ frameCount: i + 1, joypadMask: 0, maxInsns: 17000, estCu: 89_000 }));
  const packedCopy = helpers.packArcadeFrameBatches(copyrightQueue);
  assert(packedCopy.count === 14 && packedCopy.batches.length === 1 && packedCopy.batches[0].length === 14, '14 copyright frames fit one sub-tx');
  const packedCopySplit = helpers.packArcadeFrameBatches(copyrightQueue, { maxFramesPerBatch: 10 });
  assert(packedCopySplit.count === 14 && packedCopySplit.batches.length === 2 && packedCopySplit.batches[0].length === 10 && packedCopySplit.batches[1].length === 4, 'maxFramesPerBatch honored');

  // Mixed heavy + light transition frames: greedy packing stays under budget and preserves order.
  const mixedQueue = [
    { joypadMask: 0x00, maxInsns: 17000, estCu: 350_000 },
    { joypadMask: 0x01, maxInsns: 17000, estCu: 350_000 },
    { joypadMask: 0x02, maxInsns: 17000, estCu: 350_000 },
    { joypadMask: 0x04, maxInsns: 17000, estCu: 350_000 },
    { joypadMask: 0x08, maxInsns: 17000, estCu: 175_000 },
    { joypadMask: 0x10, maxInsns: 17000, estCu: 175_000 },
    { joypadMask: 0x20, maxInsns: 17000, estCu: 175_000 },
    { joypadMask: 0x40, maxInsns: 17000, estCu: 175_000 },
  ];
  const packedMixed = helpers.packArcadeFrameBatches(mixedQueue);
  assert(packedMixed.count === mixedQueue.length, 'mixed transition queue fully packed');
  assert(packedMixed.batches.length === 2 && packedMixed.batches[0].length === 3 && packedMixed.batches[1].length === 5, 'mixed heavy+light packs greedily without overflow');
  assert(JSON.stringify(packedMixed.batches.flat().map((f) => f.joypadMask)) === JSON.stringify(mixedQueue.map((f) => f.joypadMask)), 'mixed packing preserves strict frame order');
  let mixedCursor = 0;
  for (const bFrames of packedMixed.batches) {
    let sumCu = 0;
    for (let i = 0; i < bFrames.length; i++) sumCu += mixedQueue[mixedCursor + i].estCu;
    assert(sumCu <= helpers.ARCADE_SUBTX_CU_BUDGET, `mixed batch CU ${sumCu} exceeds budget`);
    assert(bFrames.slice(0, -1).every((f) => f.renderPpu === 0) && bFrames[bFrames.length - 1].renderPpu === 1, 'mixed batch renderPpu boundary');
    mixedCursor += bFrames.length;
  }
  const packedOver = helpers.packArcadeFrameBatches([
    { joypadMask: 0x01, maxInsns: 17000, estCu: 175_000 },
    { joypadMask: 0x02, maxInsns: 17000, estCu: 2_000_000 },
    { joypadMask: 0x04, maxInsns: 17000, estCu: 175_000 },
  ]);
  assert(packedOver.count === 3 && packedOver.batches.length === 3, 'oversized item gets its own 1-frame sub-tx');
  assert(packedOver.batches[1].length === 1 && packedOver.batches[1][0].joypadMask === 0x02, 'oversized frame isolated');
  assert(JSON.stringify(helpers.packArcadeFrameBatches([])) === JSON.stringify({ batches: [], batchMasks: [], count: 0 }), 'empty queue yields no batches');
  const masked = helpers.packArcadeFrameBatches([{ joypadMask: 0x1ff, maxInsns: 17000, estCu: 1 }]);
  assert(masked.batches[0][0].joypadMask === 0xff && masked.batchMasks[0] === 0xff, 'joypad masks truncated to 0xff');

  // decodeLocalTetrisMetrics BCD + sentinel + game-over classification.
  const synth = new Uint8Array(22560);
  synth[8320 + 0xa0] = 0x34;
  synth[8320 + 0xa1] = 0x12;
  synth[8320 + 0xa2] = 0x00;
  synth[16672 + 0x1e] = 0x56;
  synth[16672 + 0x1f] = 0x01;
  synth[16672 + 0x29] = 0x15;
  synth[16672 + 0x40] = 0x37;
  synth[16672 + 0x61] = 0x00;
  let synthMetrics = helpers.decodeLocalTetrisMetrics(synth);
  assert(synthMetrics.score === 1234, `synth score ${synthMetrics.score} !== 1234`);
  assert(synthMetrics.lines === 156, `synth lines ${synthMetrics.lines} !== 156`);
  assert(synthMetrics.level === 15, `synth level ${synthMetrics.level} !== 15`);
  assert(synthMetrics.hramC0 === 0x37 && synthMetrics.ffe1 === 0x00, 'synth hramC0/ffe1 decoded');
  assert(synthMetrics.inActiveGameplay === true && synthMetrics.isGameOverScreen === false, 'synth active gameplay classification');
  synth[16672 + 0x40] = 0x77;
  synthMetrics = helpers.decodeLocalTetrisMetrics(synth);
  assert(synthMetrics.lines === 0, 'hramC0 0x77 sentinel disables line decoding');
  assert(synthMetrics.inActiveGameplay === true, 'hramC0 0x77 still active gameplay when ffe1 is 0');
  synth[16672 + 0x40] = 0x00;
  synthMetrics = helpers.decodeLocalTetrisMetrics(synth);
  assert(synthMetrics.inActiveGameplay === false, 'hramC0 0x00 is not active gameplay');
  synth[8320 + 0xa1] = 0x1a;
  synthMetrics = helpers.decodeLocalTetrisMetrics(synth);
  assert(synthMetrics.score === null, 'invalid BCD score nibble decodes to null');
  synth[8320 + 0xa1] = 0x12;
  synth[16672 + 0x29] = 0x1a;
  synthMetrics = helpers.decodeLocalTetrisMetrics(synth);
  assert(synthMetrics.level === 0x1a, `non-BCD level raw byte ${synthMetrics.level}`);
  for (const f of [0x04, 0x05, 0x15, 0x16, 0x22]) {
    synth[16672 + 0x61] = f;
    assert(helpers.decodeLocalTetrisMetrics(synth).isGameOverScreen === true, `game-over ffe1 0x${f.toString(16)}`);
  }

  // Real gb_tetris.gb frames: title metrics, active gameplay metrics, and core match rules.
  const rtTitleGb = new GameBoy(rom);
  assert(rtTitleGb.init() === 0, 'realtime tetris title init failed');
  rtTitleGb.stepFrame(0, 25000, 0);
  rtTitleGb.stepFrame(0, 25000, 1);
  for (let i = 3; i <= 7; i++) rtTitleGb.stepFrame(0, i <= 4 ? 25000 : 17000, i === 7 ? 1 : 0);
  for (let i = 8; i <= 265; i++) rtTitleGb.stepFrame(0, 17000, 0);
  const rtTitleMetrics = helpers.decodeLocalTetrisMetrics(rtTitleGb.state);
  assert(rtTitleMetrics.ffe1 === 0x35, `real title ffe1 0x${rtTitleMetrics.ffe1.toString(16)} !== 0x35`);
  assert(rtTitleMetrics.hramC0 === rtTitleGb.state[16672 + 0x40], 'real title hramC0 decoded');
  assert(rtTitleMetrics.score === 0 && rtTitleMetrics.lines === 0 && rtTitleMetrics.inActiveGameplay === false, 'real title metrics decoded');
  assert(helpers.isArcadeStaticMenuFfe1(rtTitleMetrics.ffe1) === true, 'real title screen is static menu');

  const rtPlayGb = new GameBoy(rom);
  assert(rtPlayGb.init() === 0, 'realtime tetris gameplay init failed');
  rtPlayGb.stepFrame(0, 25000, 0);
  rtPlayGb.stepFrame(0, 25000, 1);
  for (let i = 3; i <= 7; i++) rtPlayGb.stepFrame(0, i <= 4 ? 25000 : 17000, i === 7 ? 1 : 0);
  for (let i = 8; i <= 265; i++) rtPlayGb.stepFrame(0, 17000, 0);
  for (let k = 0; k < 4; k++) {
    rtPlayGb.stepFrame(BTN_START, 17000, 0);
    for (let i = 0; i < 8; i++) rtPlayGb.stepFrame(0, 17000, 0);
  }
  const rtPlayMetrics = helpers.decodeLocalTetrisMetrics(rtPlayGb.state);
  assert(rtPlayMetrics.ffe1 === 0x00 && rtPlayMetrics.hramC0 !== 0, 'real gameplay ffe1=0 and hramC0!=0');
  assert(rtPlayMetrics.inActiveGameplay === true && rtPlayMetrics.isGameOverScreen === false, 'real gameplay frame classified active');
  assert(rtPlayMetrics.score === 0 && rtPlayMetrics.lines === 0, 'fresh real gameplay starts at zero score/lines');

  const rtRaw = rtPlayGb.state.slice();
  const rtSnap = rtRaw.slice(0, 16800);
  assert(helpers.arcadeStateCoreMatches(rtSnap, rtRaw) === true, 'core match identical real state');
  const rtMetaFbDiff = rtRaw.slice();
  rtMetaFbDiff[80] ^= 0xff;
  rtMetaFbDiff[112] ^= 0xff;
  rtMetaFbDiff[16800] ^= 0xff;
  rtMetaFbDiff[22559] ^= 0xff;
  assert(helpers.arcadeStateCoreMatches(rtSnap, rtMetaFbDiff) === true, 'core match ignores header metadata and framebuffer');
  const rtLowDiff = rtRaw.slice();
  rtLowDiff[0] ^= 0x01;
  assert(helpers.arcadeStateCoreMatches(rtSnap, rtLowDiff) === false, 'core match detects byte 0 diff');
  const rtVramDiff = rtRaw.slice();
  rtVramDiff[128] ^= 0x01;
  assert(helpers.arcadeStateCoreMatches(rtSnap, rtVramDiff) === false, 'core match detects VRAM diff');
  const rtLastCoreDiff = rtRaw.slice();
  rtLastCoreDiff[16799] ^= 0x01;
  assert(helpers.arcadeStateCoreMatches(rtSnap, rtLastCoreDiff) === false, 'core match detects last core byte diff');
  assert(helpers.arcadeStateCoreMatches(rtSnap, rtRaw.subarray(0, 16799)) === false, 'core match rejects short on-chain raw');

  // Rollback-replay exactness: modified intermediate on-chain state + 12 pending frames
  // equals a fresh GameBoy byte-for-byte across all 22,560 bytes.
  const rollbackMasks = [
    BTN_LEFT, 0, BTN_RIGHT, BTN_DOWN, 0, BTN_A,
    BTN_DOWN, BTN_RIGHT, 0, BTN_LEFT, BTN_DOWN, BTN_RIGHT,
  ];
  const rollbackInsns = 17000;
  const rbLocalGb = new GameBoy(rom);
  rbLocalGb.state.set(rtRaw);
  for (let i = 0; i < rollbackMasks.length; i++) {
    assert(rbLocalGb.stepFrame(rollbackMasks[i], rollbackInsns, 1) === 0, `rollback local frame ${i} failed`);
  }
  const onchainRaw = rtRaw.slice();
  onchainRaw[8320 + 0x0123] ^= 0x5a;
  onchainRaw[16672 + 0x20] ^= 0x33;
  rbLocalGb.state.set(onchainRaw);
  for (let i = 0; i < rollbackMasks.length; i++) {
    assert(rbLocalGb.stepFrame(rollbackMasks[i], rollbackInsns, i === rollbackMasks.length - 1 ? 1 : 0) === 0, `rollback replay frame ${i} failed`);
  }
  const rbFreshGb = new GameBoy(rom);
  rbFreshGb.state.set(onchainRaw);
  for (let i = 0; i < rollbackMasks.length; i++) {
    assert(rbFreshGb.stepFrame(rollbackMasks[i], rollbackInsns, i === rollbackMasks.length - 1 ? 1 : 0) === 0, `fresh replay frame ${i} failed`);
  }
  let rollbackDiffs = 0;
  let firstRollbackDiff = -1;
  for (let i = 0; i < STATE_SIZE; i++) {
    if (rbLocalGb.state[i] !== rbFreshGb.state[i]) {
      rollbackDiffs++;
      if (firstRollbackDiff === -1) firstRollbackDiff = i;
    }
  }
  assert(rollbackDiffs === 0, `rollback replay produced ${rollbackDiffs} byte diffs vs fresh GameBoy (first at ${firstRollbackDiff})`);
  assert(helpers.arcadeStateCoreMatches(rbLocalGb.state.slice(0, 16800), rbFreshGb.state) === true, 'rollback final core matches fresh state');

  // -------------------------------------------------------------------------
  // GrokBoy Bit Hopper: 2,048 B ROM telemetry, CU estimate, 12..16-frame batching.
  // -------------------------------------------------------------------------
  // Hopper input labels (A/UP = Jump, START = Start); Tetris labels stay Rotate/Drop.
  assert(helpers.arcadeInputLabel(BTN_A, 'bit_hopper') === 'Jump', 'hopper A labelled Jump');
  assert(helpers.arcadeInputLabel(BTN_UP, 'bit_hopper') === 'Jump', 'hopper UP labelled Jump');
  assert(helpers.arcadeInputLabel(BTN_START, 'bit_hopper') === 'Start', 'hopper START labelled Start');
  assert(helpers.arcadeInputLabel(BTN_A | BTN_START, 'bit_hopper') === 'Jump / Start', 'hopper A+START label');
  assert(helpers.arcadeInputLabel(BTN_A, 'tetris') === 'Rotate', 'tetris A still labelled Rotate');
  assert(helpers.arcadeInputLabel(BTN_UP, 'tetris') === 'Drop', 'tetris UP still labelled Drop');

  // Synthetic decodeLocalHopperMetrics: BH magic, LE score/chips/speed, phase classes, clamp.
  const emptyHopper = helpers.decodeLocalHopperMetrics(new Uint8Array(22560));
  assert(emptyHopper.score === 0 && emptyHopper.lines === 0 && emptyHopper.chips === 0 && emptyHopper.level === 1 && emptyHopper.phase === 0,
    'hopper metrics default when BH magic missing');
  assert(emptyHopper.inActiveGameplay === false && emptyHopper.isGameOverScreen === false, 'missing BH magic is neither active nor game over');
  const synthHop = new Uint8Array(22560);
  synthHop[8320] = 0x42;
  synthHop[8320 + 1] = 0x48;
  synthHop[8320 + 2] = 0x01;
  new DataView(synthHop.buffer).setUint32(8320 + 4, 123456, true);
  new DataView(synthHop.buffer).setUint16(8320 + 8, 7, true);
  synthHop[8320 + 10] = 3;
  const synthHopM = helpers.decodeLocalHopperMetrics(synthHop);
  assert(synthHopM.score === 123456 && synthHopM.chips === 7 && synthHopM.lines === 7 && synthHopM.level === 3 && synthHopM.phase === 1, 'hopper synthetic telemetry decode');
  assert(synthHopM.inActiveGameplay === true && synthHopM.isGameOverScreen === false, 'hopper synthetic active classification');
  synthHop[8320 + 2] = 0x02;
  synthHop[8320 + 10] = 0;
  const synthHopGo = helpers.decodeLocalHopperMetrics(synthHop);
  assert(synthHopGo.isGameOverScreen === true && synthHopGo.inActiveGameplay === false && synthHopGo.level === 1, 'hopper game-over + speed defaults to 1');
  new DataView(synthHop.buffer).setUint32(8320 + 4, 0xffffffff, true);
  assert(helpers.decodeLocalHopperMetrics(synthHop).score === 999999, 'hopper score clamped to 999999');

  // Real docs/roms/gb_hopper.gb stepped through title (phase 0), active gameplay (phase 1, score > 0, chip collected) and Game Over (phase 2).
  const hopperRom = readFileSync(resolve(here, '../docs/roms/gb_hopper.gb'));
  assert(hopperRom.length === 2048, `gb_hopper.gb length ${hopperRom.length} !== 2048`);
  const hopGb = new GameBoy(hopperRom);
  assert(hopGb.init() === 0, `hopper ROM init failed (${hopGb.init()})`);
  for (let f = 0; f <= 5; f++) assert(hopGb.stepFrame(0, 25000, 1) === 0, `hopper title frame ${f} failed`);
  const hopTitleM = helpers.decodeLocalHopperMetrics(hopGb.state);
  assert(hopTitleM.phase === 0 && hopTitleM.inActiveGameplay === false && hopTitleM.isGameOverScreen === false, 'hopper title phase 0 classification');
  assert(hopTitleM.score === 0 && hopTitleM.chips === 0 && hopTitleM.lines === 0 && hopTitleM.level === 1, 'hopper title telemetry zeros + speed 1');
  assert(hopGb.state[8320] === 0x42 && hopGb.state[8320 + 1] === 0x48, 'hopper BH magic in WRAM');
  const hopQueue = [];
  let hopActiveM = null;
  let hopGameOverM = null;
  const hopFrameInsns = 10000;
  for (let f = 6; f <= 130; f++) {
    const joy = (f === 6 || f === 87) ? BTN_A : 0;
    assert(hopGb.stepFrame(joy, 25000, 1) === 0, `hopper frame ${f} failed`);
    const estCu = helpers.estimateArcadeFrameCu({ realInsns: hopGb.lastRealInsns, ffe1: 0, maxInsns: hopFrameInsns, cartId: 'bit_hopper' });
    assert(estCu === 68_000 + hopGb.lastRealInsns * 22, `hopper estCu ${estCu} formula mismatch at frame ${f}`);
    hopQueue.push({ frameCount: f, joypadMask: joy, maxInsns: hopFrameInsns, estCu });
    const m = helpers.decodeLocalHopperMetrics(hopGb.state);
    if (f === 102) hopActiveM = m;
    if (f === 128) hopGameOverM = m;
  }
  assert(hopActiveM && hopActiveM.phase === 1 && hopActiveM.inActiveGameplay === true && hopActiveM.isGameOverScreen === false, 'hopper active phase 1 classification');
  assert(hopActiveM.score === 41 && hopActiveM.chips === 1 && hopActiveM.lines === 1 && hopActiveM.level === 1, `hopper active telemetry ${JSON.stringify(hopActiveM)}`);
  assert(hopGameOverM && hopGameOverM.phase === 2 && hopGameOverM.isGameOverScreen === true && hopGameOverM.inActiveGameplay === false, 'hopper game over phase 2 classification');
  assert(hopGameOverM.score === 45 && hopGameOverM.chips === 1 && hopGameOverM.level === 2, `hopper game over telemetry ${JSON.stringify(hopGameOverM)}`);
  assert(hopGameOverM.score > 0, 'hopper game over preserves positive score');

  // 56 FPS CU estimate + batching: 12..16 hopper frames per sub-tx (60..75 frames per 5-tx bundle).
  assert(helpers.estimateArcadeFrameCu({ realInsns: 500, cartId: 'bit_hopper' }) === 79_000, 'hopper realInsns CU formula');
  assert(helpers.estimateArcadeFrameCu({ realInsns: 500 }) === 166_000, 'tetris realInsns CU formula unchanged');
  const packedHop = helpers.packArcadeFrameBatches(hopQueue);
  assert(packedHop.count === 75 && packedHop.batches.length === 5, `hopper bundle frames=${packedHop.count} batches=${packedHop.batches.length} (expected 75 / 5)`);
  let hopCursor = 0;
  for (let b = 0; b < packedHop.batches.length; b++) {
    const bFrames = packedHop.batches[b];
    assert(bFrames.length >= 12 && bFrames.length <= 16, `hopper batch ${b} length ${bFrames.length} outside 12..16`);
    assert(bFrames.slice(0, -1).every((f) => f.renderPpu === 0) && bFrames[bFrames.length - 1].renderPpu === 1, `hopper batch ${b} renderPpu boundary`);
    let sumCu = 0;
    for (let i = 0; i < bFrames.length; i++) sumCu += hopQueue[hopCursor + i].estCu;
    assert(sumCu <= helpers.ARCADE_SUBTX_CU_BUDGET, `hopper batch ${b} CU ${sumCu} exceeds budget`);
    hopCursor += bFrames.length;
  }
  assert(hopCursor === 75, `hopper batch cursor ${hopCursor} !== 75`);
  const hopHeavyQueue = Array.from({ length: 30 }, (_, i) => ({
    frameCount: i + 1,
    joypadMask: 0,
    maxInsns: hopFrameInsns,
    estCu: 68_000 + 1146 * 22,
  }));
  const packedHopHeavy = helpers.packArcadeFrameBatches(hopHeavyQueue);
  assert(packedHopHeavy.count === 30 && packedHopHeavy.batches.length === 3, 'hopper heavy chip frames pack into 3 sub-txs');
  assert(packedHopHeavy.batches[0].length === 13 && packedHopHeavy.batches[1].length === 13, 'hopper heavy frames pack 13 per sub-tx');
  for (let b = 0; b < packedHopHeavy.batches.length - 1; b++) {
    assert(packedHopHeavy.batches[b].length >= 12 && packedHopHeavy.batches[b].length <= 16, `hopper heavy batch ${b} length in 12..16`);
    assert(packedHopHeavy.batches[b].length * 93_212 <= helpers.ARCADE_SUBTX_CU_BUDGET, `hopper heavy batch ${b} under CU budget`);
  }

  // Static docs/assets/carts/bit_hopper.webp: exists, non-empty, valid RIFF/WEBP at 440x520.
  const hopperWebpPath = resolve(here, '../docs/assets/carts/bit_hopper.webp');
  assert(existsSync(hopperWebpPath), 'docs/assets/carts/bit_hopper.webp exists');
  const hopperWebp = readFileSync(hopperWebpPath);
  assert(hopperWebp.length > 1000, `bit_hopper.webp non-empty (${hopperWebp.length} bytes)`);
  assert(hopperWebp.toString('ascii', 0, 4) === 'RIFF' && hopperWebp.toString('ascii', 8, 12) === 'WEBP', 'bit_hopper.webp is valid RIFF/WEBP');
  let webpW = 0, webpH = 0;
  const webpFourcc = hopperWebp.toString('ascii', 12, 16);
  if (webpFourcc === 'VP8X') {
    webpW = 1 + (hopperWebp[24] | (hopperWebp[25] << 8) | (hopperWebp[26] << 16));
    webpH = 1 + (hopperWebp[27] | (hopperWebp[28] << 8) | (hopperWebp[29] << 16));
  } else if (webpFourcc === 'VP8 ') {
    webpW = (hopperWebp[26] | (hopperWebp[27] << 8)) & 0x3fff;
    webpH = (hopperWebp[28] | (hopperWebp[29] << 8)) & 0x3fff;
  } else if (webpFourcc === 'VP8L') {
    webpW = 1 + (((hopperWebp[22] & 0x3f) << 8) | hopperWebp[21]);
    webpH = 1 + (((hopperWebp[24] & 0x0f) << 10) | (hopperWebp[23] << 2) | ((hopperWebp[22] & 0xc0) >> 6));
  }
  assert(webpW === 440 && webpH === 520, `bit_hopper.webp dimensions ${webpW}x${webpH} !== 440x520`);
}

// (e) Two-view page structure: Signatures simulation + Tetris Mainnet arcade,
// no legacy drawer/modal/mode toggle, Compete… shorthand naming, full address intact.
{
  const html = readFileSync(resolve(here, '../docs/index.html'), 'utf8');
  const app = readFileSync(resolve(here, '../docs/app.js'), 'utf8');
  const css = readFileSync(resolve(here, '../docs/style.css'), 'utf8');
  const badShort = `Competes${String.fromCharCode(0x2026)}`;

  assert(html.includes('data-view="signatures"') && html.includes('data-view="tetris"') && html.includes('data-view="bit_hopper"'), 'view switch offers Signatures, Tetris, and Bit Hopper');
  // Three-tab dock: blue GitHub link (left), recessed Signatures/Tetris/Bit Hopper tabs (center), blue Lean proofs (right).
  assert(html.includes('id="viewSignaturesBtn"') && html.includes('id="viewTetrisBtn"') && html.includes('id="viewHopperBtn"'), 'three segmented dock view buttons present');
  assert(html.includes('id="viewHopperBtn"') && html.includes('>Bit Hopper<') && html.includes('data-view="bit_hopper"'), '#viewHopperBtn tab present with Bit Hopper label');
  assert(html.includes('id="dockGithubLink"') && html.includes('href="https://github.com/socialitehermit/gameboy"'), 'blue GitHub dock button present');
  assert(html.includes('id="openProofsBtn"') && html.includes('id="proofsCountBadge"'), 'Lean proofs dock button present');
  assert(!html.includes('id="viewSwitchBtn"') && !app.includes('viewSwitchBtn'), 'old toggle switch removed');
  assert(!app.includes('openProofsBtn.hidden') && !app.includes('dockGithubLink.hidden'), 'dock buttons stay visible on both views');
  assert(css.includes('.dock-nav') && css.includes('.dock-nav-btn.active'), 'segmented dock nav styled');
  assert(!css.includes('.mode-switch') && !css.includes('.ms-track') && !css.includes('.ms-thumb') && !css.includes('.ms-opt'), 'old mode-switch CSS deleted');

  assert(html.includes('id="sigLeftCol"') && html.includes('id="sigRightCol"'), 'signatures columns present');
  assert(html.includes('id="tetrisLeftCol"') && html.includes('id="tetrisRightCol"'), 'tetris columns present');
  assert(html.includes('id="tetrisStartBox"') && html.includes('id="tetrisLiveBox"') && html.includes('id="tetrisTopupDetails"'), 'tetris start/live/topup boxes present');
  assert(html.includes('id="tetrisNameInput"') && html.includes('maxlength="16"') && html.includes('placeholder="Enter your name (1–16 chars)"'), 'required leaderboard name input present');
  assert(html.includes('id="startTetrisRunBtn"') && html.includes('id="leaveCabinetBtn"'), 'start and leave cabinet buttons present');
  assert(html.includes('id="leaderboardRows"') && html.includes('id="refreshLeaderboardBtn"'), 'integrated leaderboard present');
  assert(!html.includes('id="dockCabinetsBadge"') && !app.includes('dockCabinetsBadge'), 'dock cabinet badge removed');
  assert(html.includes('style.css?v=33') && html.includes('app.js?v=64') && html.includes('viewer3d.js?v=23'), 'cache busters bumped');
  assert(html.includes('property="og:image" content="https://gameboy.hrmt.cc/og.png?v=2"') && html.includes('name="twitter:card" content="summary_large_image"'), 'OpenGraph and Twitter large image tags wired');
  assert(html.includes('content="100% on-chain GameBoy!"') && !html.includes('sign it on-chain'), 'human OpenGraph title and updated meta description');
  const ogBytes = readFileSync(resolve(here, '../docs/og.png'));
  assert(ogBytes[0] === 0x89 && ogBytes[1] === 0x50 && ogBytes.readUInt32BE(16) === 1200 && ogBytes.readUInt32BE(20) === 630, 'docs/og.png is a valid 1200x630 PNG');
  assert(html.includes('id="mobileGate"') && html.includes('Please open on desktop to try!'), 'desktop-only phone gate window present');
  assert(css.includes('--col-max-h') && css.includes('scrollbar-gutter: stable'), 'Tetris card bounded to controls bottom with scrollable tx feed');
  assert(app.includes("import('./viewer3d.js?v=23')"), 'viewer3d dynamic import cache buster bumped');
  const viewer3dSource = readFileSync(resolve(here, '../docs/viewer3d.js'), 'utf8');
  assert(viewer3dSource.includes("./cartridge_art.js?v=11"), 'cartridge_art import cache buster bumped');
  assert(html.includes('Competes2zprAMzXTGK5m8UG7pC9Cx5pGUJTfHgUNhcA'), 'full 44-char sponsor address preserved');
  assert(html.includes('Compete…') && !html.includes(badShort), 'index.html uses Compete… shorthand only');

  // Restored Tetris cartridge slot on Signatures + real title screen + seated cartridge API.
  assert(html.includes('id="tetrisCartSlot"'), 'Tetris cartridge slot present under #cartGrid');
  assert(html.includes('id="cartGrid"') && html.indexOf('id="cartGrid"') < html.indexOf('id="tetrisCartSlot"'), 'Tetris cartridge slot follows #cartGrid');
  assert(app.includes('GAME_CARTS') && app.includes("id: 'bit_hopper'") && app.includes("title: 'Bit Hopper'") && app.includes("tag: 'GROKBOY'"), 'Bit Hopper cartridge card defined alongside Tetris');
  assert(css.includes('grid-template-columns: repeat(2, minmax(0, 1fr))') && css.includes('.tetris-cart-slot .cart-btn { width: 100%; }'), 'balanced 2-column arcade cartridge shelf');
  assert(html.includes('assets/carts/tetris.webp?v=5') && html.includes('Live on Solana · 5 arcade cabinets'), 'Tetris cartridge header strip present');
  assert(app.includes('assets/carts/${cart.id}.webp') && app.includes('TETRIS_CART'), 'Tetris cartridge card rendered from shared cart button');
  assert(app.includes('setSeatedCartridge') && app.includes('playCartridgeInsert') && app.includes('setActiveUse') && app.includes('notifyUserInput'), 'viewer3d instance API wired with feature checks');
  assert(app.includes('ensureTetrisTitlePreview') && app.includes('tetrisTitleFb') && app.includes("roms/gb_tetris.gb"), 'authentic Game Boy Tetris title preview helper present');
  assert(!app.includes('drawTetrisAttract'), 'fake purple attract poster deleted');
  assert(app.includes('Loading Tetris title screen on Solana…') && app.includes('queuedTitleStart'), 'queued Start during copyright countdown handled');
  // Dynamic per-game arcade chrome (Tetris vs Bit Hopper labels, icons, telemetry, leaderboard).
  assert(html.includes('id="arcadeWinTitle"') && html.includes('id="arcadeCartImg"') && html.includes('id="arcadeGameName"') && html.includes('id="arcadeGameSub"'), 'arcade header element IDs present');
  assert(html.includes('id="tLinesLabel"') && html.includes('id="tLevelLabel"') && html.includes('id="leaderboardSub"'), 'dynamic telemetry/leaderboard label IDs present');
  assert(app.includes("arcadeWinTitle.textContent = hopper ? 'Bit Hopper on Solana' : 'Tetris on Solana'"), 'window title switches per game');
  assert(app.includes("assets/carts/bit_hopper.webp?v=1") && app.includes("assets/carts/tetris.webp?v=5"), 'header cartridge icon switches per game');
  assert(app.includes("tLinesLabel.textContent = hopper ? 'Chips' : 'Lines'") && app.includes("tLevelLabel.textContent = hopper ? 'Speed' : 'Level'"), 'telemetry labels switch Score/Chips/Speed vs Score/Lines/Level');
  assert(app.includes("leaderboardSub.textContent = hopper") && app.includes('Live Bit Hopper scores verified on Solana. Your first game is free.'), 'leaderboard subtitle switches per game');
  assert(app.includes("startTetrisRunBtn.textContent = arcadePlayButtonLabel(game)") && app.includes("'Play Bit Hopper' : 'Play Tetris'"), 'start button label switches per game');
  assert(app.includes('decodeLocalHopperMetrics') && app.includes('renderGameTitlePreview') && app.includes('activeArcadeGame'), 'Bit Hopper local metrics, title preview, and active game state wired');
  assert(app.includes('loadHopperRomBytes') && app.includes("fetch('roms/gb_hopper.gb')") && app.includes('hopperRomBytesCache'), 'Bit Hopper 2,048 B ROM loader wired');
  assert(app.includes('autoSkipCreditsPending = gameId === \'tetris\' && arcadeLastFrameCount < 256'), 'Frame-255 credits auto-skip limited to Tetris');
  assert(app.includes("arcadeLocalGb.state[8320 + 2] === 0x00"), 'Bit Hopper static title phase 0 pauses the local ticker');
  assert(app.includes("estimateArcadeFrameCu({") && app.includes("cartId: activeArcadeGame"), 'per-game CU estimator wired into ticker');
  assert(app.includes('arcadeInputLabel(packed.batchMasks[i] || 0, activeArcadeGame)'), 'per-game input labels wired into tx rows');
  assert(app.includes("leaderboard?game=${encodeURIComponent(requestGame)}") && app.includes('game: requestGame'), 'per-game leaderboard request + render key');
  assert(app.includes('activeSlotPubkey') && app.includes('activeCartId') && app.includes('honorActiveLeaseCart'), 'active cabinet lease cartridge honored after reload');
  assert(app.includes('gameBests?.[activeArcadeGame]') && app.includes('bestScore'), 'per-game personal best pill reads gameBests');
  assert(app.includes("count === 1 ? 'chip' : 'chips'") && app.includes('· Speed ${arcadeLevelNum(go.level)}'), 'Game Over meta formats chips/speed for Bit Hopper');
  assert(app.includes('packArcadeFrameBatches') && app.includes('estimateArcadeFrameCu') && app.includes('arcadeStateCoreMatches') && app.includes('decodeLocalTetrisMetrics'), 'real-time prediction, multi-batch packing, metrics, and rollback verification wired');
  assert(!app.includes('bootedEarly ? maxFramesPerTx'), 'old lockstep adaptive frame ramp deleted');

  // Spatial controls deck under the Chromatic.
  assert(html.includes('id="gameHelp"') && html.includes('help-cluster'), 'game help control deck present');
  assert(html.includes('help-dpad') && html.includes('key-up') && html.includes('key-left') && html.includes('key-down') && html.includes('key-right'), 'inverted-T D-pad clusters present');
  assert(html.includes('>W<') && html.includes('>A<') && html.includes('>S<') && html.includes('>D<'), 'WASD keypad present');
  assert(html.includes('>Move<') && html.includes('>Actions<') && html.includes('>System<'), 'control clusters labelled');
  assert(html.includes('>Select<') && html.includes('>Start<') && html.includes('Or click the buttons directly on the Game Boy'), 'system keys and hint present');
  assert(app.includes('applySignatureCartUI()') && app.includes('gameHelp.hidden = false'), 'controls shown for signature cartridges and Tetris');

  // Clean 4-column leaderboard + human telemetry + glitch-free polling.
  assert(html.includes('id="tScore"') && html.includes('id="tLines"') && html.includes('id="tLevel"') && !html.includes('id="tBatch"'), 'Score / Lines / Level telemetry');
  assert(!html.includes('Lines &middot; Lv') && !html.includes('Lines · Lv') && !html.includes('LINES'), 'no Lines · Lv label slop');
  assert(!html.includes('lb-lines') && !app.includes('lb-lines') && !css.includes('.lb-lines'), 'lb-lines column deleted');
  assert(html.includes('<span>#</span>') && html.includes('<span>Player</span>') && html.includes('<span class="lb-proof-h">Tx</span>'), '4-column leaderboard headers');
  assert(css.includes('grid-template-columns: 28px minmax(0, 1fr) 72px 76px'), '4-column aligned leaderboard grid');
  assert(app.includes('leaderboardLoadedOnce') && app.includes('lastLeaderboardRenderKey') && app.includes('if (leaderboardLoadedOnce && renderKey === lastLeaderboardRenderKey) return;'), 'leaderboard render keyed to skip unchanged DOM rebuilds');
  assert(app.includes('async function loadLeaderboard({ silent = false, game = activeArcadeGame } = {})'), 'silent leaderboard poll + per-game selection supported');
  assert(app.includes('https://solscan.io/tx/'), 'Solscan transaction links used');

  // Human game units + wallet gate + connected dropdown + live mainnet tx feed.
  assert(html.includes('Add more games (0.01 SOL ≈ 20 games)') && app.includes("'Add more games (0.01 SOL ≈ 20 games)'"), 'human top-up summary copy');
  assert(html.includes('0.01 SOL ≈ 20 games') && html.includes('Send 0.01 SOL (~20 games)'), 'human game rate copy in Step 2');
  assert(html.includes('id="arcadeStep2Locked"') && html.includes('id="arcadeStep2Unlocked"') && html.includes('id="arcadeAddressWrap"'), 'Step 1 -> Step 2 wallet gate elements present');
  assert(html.includes('Save your sending wallet in Step 1 first to unlock the deposit address'), 'locked Step 2 copy present');
  assert(html.includes('id="arcadeWalletSaved"') && html.includes('id="useWalletBtn"'), 'saved wallet badge and Use Wallet button present');
  assert(app.includes('arcadeStep2Locked.hidden = hasWallet') && app.includes('arcadeStep2Unlocked.hidden = !hasWallet'), 'wallet gate toggled in JS');
  assert(css.includes('.topup-details[open] > summary { border-bottom: 1px solid var(--hairline); }'), 'connected accordion header border');
  assert(html.includes('id="tetrisTxSection"') && html.includes('id="tetrisTxCount"') && html.includes('id="tetrisTxEmpty"') && html.includes('id="tetrisTxFeed"'), 'live Mainnet transactions section present');
  assert(app.includes('pushTetrisTxRow') && app.includes('resetTetrisTxFeed') && app.includes('Game started') && app.includes('Cartridge boot'), 'boot tx rows wired');
  assert(app.includes("title: 'Game over · Score ' + onchainScore.toLocaleString('en-US')") && app.includes("tag: 'FINAL'"), 'game over tx row wired');
  assert(app.includes('const TETRIS_TX_MAX_ROWS = 400'), 'tx feed keeps full run up to 400 rows down to BOOT');

  // Human copywriting on Signatures + Tetris, zero engineering X-ray.
  assert(html.includes('>Transaction Preview<') && html.includes('>Security<') && html.includes('id="mSecurity"') && !html.includes('id="mCu"'), 'right window human title and Security metric');
  assert(html.includes('Tap 4-button passphrase (0/4)') && html.includes('Auto-tap demo key (↑ ↓ ← →)'), 'human keyless passphrase copy');
  assert(html.includes('This cartridge stores no private key.'), 'human keyless note');
  assert(html.includes('Your Solana Transactions') && html.includes('Live Tetris scores verified on Solana. Your first game is free.'), 'human Tetris copy');
  assert(html.includes('>Tetris on Solana<') && html.includes('Your name for the leaderboard') && html.includes('>Play Tetris<'), 'Tetris left column copy');
  for (const xray of ['8-BIT LR35902', 'LR35902', 'RFC 8032', '16,299', 'B ZEROED', 'GameBoyCab', 'STANDBY  ·  NO CARTRIDGE', 'SELECT A CARTRIDGE', 'MAINNET TETRIS']) {
    assert(!html.includes(xray), `index.html must not contain X-ray copy ${xray}`);
  }
  for (const xray of ['8-BIT LR35902', 'RFC 8032', '16,299', 'B ZEROED', 'GameBoyCab', 'STANDBY  ·  NO CARTRIDGE', 'SELECT A CARTRIDGE', 'MAINNET TETRIS']) {
    assert(!app.includes(xray), `app.js must not contain X-ray copy ${xray}`);
  }
  assert(app.includes('Signing memory wiped clean across 8 passes · Zero key bytes stored on cartridge'), 'human scrub strip clean copy');
  assert(app.includes('Wiping signing memory (${rounds}/8 passes)…'), 'human scrub strip in-progress copy');
  assert(app.includes('Signed & wiped memory clean (${secs}s)'), 'human signing row copy');
  assert(app.includes('Opened ${activeCart.title}') && app.includes('Simulated locally · Tap buttons to review'), 'human boot row copy');

  // Fonts: zero monospace anywhere in frontend sources.
  const fontsCss = readFileSync(resolve(here, '../docs/vendor/fonts/fonts.css'), 'utf8');
  assert(!fontsCss.includes('IBM Plex Mono') && !fontsCss.includes('monospace'), 'fonts.css keeps Inter only');
  for (const [name, src] of [['index.html', html], ['style.css', css], ['app.js', app], ['fonts.css', fontsCss]]) {
    for (const bad of ['IBM Plex Mono', '--font-mono', 'ui-monospace', 'SFMono', 'Menlo', 'monospace', 'play forever', 'forever', '2,000 txs', '2000 txs', 'tx credits']) {
      assert(!src.includes(bad), `${name} must not contain ${JSON.stringify(bad)}`);
    }
  }
  assert(css.includes('code, pre, kbd, samp { font-family: var(--font-sans); }'), 'UA monospace reset present');
  assert(app.includes('"Inter", "Helvetica Neue", -apple-system, sans-serif'), 'canvas text uses Inter sans-serif');

  // Zero monospace fonts anywhere in docs/ (html/css/js/json sources, including vendor CSS).
  const scanDocsFonts = (dir) => {
    for (const name of readdirSync(dir)) {
      const full = resolve(dir, name);
      const st = statSync(full);
      if (st.isDirectory()) { scanDocsFonts(full); continue; }
      if (!/\.(html|css|js|json)$/i.test(name)) continue;
      const src = readFileSync(full, 'utf8');
      for (const bad of ['IBM Plex Mono', '--font-mono', 'ui-monospace', 'SFMono', 'Menlo', 'monospace']) {
        assert(!src.includes(bad), `docs/${full.slice(resolve(here, '../docs').length + 1)} must not contain ${JSON.stringify(bad)}`);
      }
    }
  };
  scanDocsFonts(resolve(here, '../docs'));

  for (const removed of ['modeSwitchBtn', 'sessionDrawer', 'legacyPane', 'openLeaderboardBtn', 'leaderboardModal', 'tetrisSlot', 'exportTxnsBtn', 'gameControls', 'dockCabinetsBadge']) {
    assert(!html.includes(removed), `index.html must not contain removed ${removed}`);
    assert(!app.includes(removed), `app.js must not contain removed ${removed}`);
  }
  for (const removedFn of ['ensureOnChainStateAccount', 'activateLiveSession', 'runOnChainEd25519Signing', 'runArcadeEd25519Signing', 'sendOnChainButton', 'sendArcadeButton', 'runOnChainGameLoop', 'openLeaderboardModal', 'closeLeaderboardModal', 'drawTetrisAttract', 'updateDockCabinetsBadge']) {
    assert(!app.includes(removedFn), `app.js must not contain removed ${removedFn}`);
  }
  assert(!app.includes(badShort), 'app.js has zero references to removed wallet shorthand');
  assert(app.includes("from './web3_loader.js"), 'web3_loader kept for wallet SOL top-up');
  assert(app.includes('sendSolBtn') && app.includes('recoverWalletBtn'), 'wallet top-up and recovery kept');
  assert(app.includes("navigator.sendBeacon('/api/release'"), 'pagehide release beacon wired');
  assert(app.includes('body: { cartId: activeArcadeGame, displayName: name }'), 'boot posts active arcade cartId + displayName');
  assert(app.includes("arcadeApi('release'"), 'Leave Cabinet calls POST /api/release');

  assert(app.includes("from './solana_gb.js?v=20'") && app.includes("theme: 'hopper'"), 'Bit Hopper uses 4-tone retro green hopper LCD palette');
  {
    const testFb = new Uint8Array(FB_SIZE);
    testFb[0] = 0b00_11_00_00; // pixel 0 = shade 0 (sky), pixel 1 = shade 3 (ink)
    const rgba = new Uint8Array(160 * 144 * 4);
    renderFbToRgba(testFb, rgba, { theme: 'hopper', scale: 1 });
    const skyLum = rgba[0] + rgba[1] + rgba[2];
    const inkLum = rgba[4] + rgba[5] + rgba[6];
    assert(skyLum > 500 && inkLum < 120 && skyLum > inkLum * 5, `hopper palette maps shade 0 bright (${skyLum}) and shade 3 dark (${inkLum})`);
  }

  // Every getElementById in app.js must resolve to an element in index.html.
  const domIds = new Set([...html.matchAll(/\sid="([^"]+)"/g)].map((m) => m[1]));
  const usedIds = [...new Set([...app.matchAll(/getElementById\('([^']+)'\)/g)].map((m) => m[1]))];
  assert(usedIds.length > 30, `expected >30 DOM ids referenced, got ${usedIds.length}`);
  for (const id of usedIds) assert(domIds.has(id), `app.js getElementById('${id}') missing from index.html`);
}

console.log(`checks passed: ${passed}`);
console.log('PASS');
