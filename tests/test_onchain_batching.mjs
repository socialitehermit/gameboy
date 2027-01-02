// Proves RPC error handling and adaptive Tetris on-chain batching against real ROM frames.
// Plain Node, no dependencies. Run: node tests/test_onchain_batching.mjs
import { readFileSync } from 'node:fs';
import { fileURLToPath } from 'node:url';
import { dirname, resolve } from 'node:path';
import { SolanaRpc, parseStateAccount, STATE_SIZE } from '../docs/solana_gb.js';
import {
  GameBoy, COMPACT_STATE_SIZE, OFF_FB, FB_SIZE,
  packCompactState, unpackStateBytes, renderPpuInPlace,
  BTN_A, BTN_UP, BTN_DOWN, BTN_LEFT, BTN_RIGHT,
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
    `${block}\nreturn { ARCADE_STORAGE_TOKEN_KEY, ARCADE_SPONSOR_PUBKEY, ARCADE_NAME_STORAGE_KEY, ARCADE_NAME_MAX, ARCADE_NAME_REQUIRED_MSG, ARCADE_COMPETE_NAME, MAX_TRANSIENT_STEP_RETRIES, arcadeTokenFromStorage, arcadeApiHeaders, arcadeCleanName, arcadeNameValid, arcadeGamesFromCredits, arcadeAllowanceLabel, arcadeCabinetLabel, arcadeBestLabel, arcadeTopupSummary, arcadeViewFromLocation, arcadeRecoverMessage, arcadeTopupLamports, arcadeNeedsTopup, isTransientArcadeStepStatus, arcadeStepRetryDelayMs, buildArcadeFrameBatch };`,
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
  assert(helpers.arcadeAllowanceLabel({ freeState: 2, txCredits: 2000 }) === '~20 games left', 'allowance paid credits');
  assert(helpers.arcadeAllowanceLabel({ freeState: 2, txCredits: 100 }) === '~1 game left', 'allowance one paid game');
  assert(helpers.arcadeAllowanceLabel({ freeState: 2, txCredits: 0 }) === 'Free game used', 'allowance exhausted');
  assert(helpers.arcadeAllowanceLabel(null) === 'Add games to play', 'allowance missing player');

  // Cabinet availability + personal best labels.
  assert(helpers.arcadeCabinetLabel(5, 5) === '5 / 5 cabinets open', 'cabinets all open');
  assert(helpers.arcadeCabinetLabel(3, 5) === '3 / 5 cabinets open', 'cabinets partial');
  assert(helpers.arcadeCabinetLabel(0, 5) === '0 / 5 cabinets open', 'cabinets none open');
  assert(helpers.arcadeCabinetLabel(4) === '4 / 5 cabinets open', 'cabinet label defaults total to 5');
  assert(helpers.arcadeBestLabel(1240) === 'Best: 1,240', 'best score label');
  assert(helpers.arcadeBestLabel(0) === '', 'best score hidden at zero');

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
  assert(appSource.includes('tapGameMask |= sentTap'), 'transient retry restores queued tap');
  assert(appSource.includes('if (usedAutoSkip) autoSkipCreditsPending = true;'), 'transient retry restores Frame-255 credits skip');

  // Frame batching: 1..14 frames, renderPpu only on the final frame.
  const batch = helpers.buildArcadeFrameBatch({ joypadMask: 0x15, framesPerTx: 14, maxInsns: 17000 });
  assert(batch.length === 14, `frame batch length ${batch.length}`);
  assert(batch.every((f) => f.joypadMask === 0x15 && f.maxInsns === 17000), 'frame batch preserves mask/maxInsns');
  assert(batch.slice(0, -1).every((f) => f.renderPpu === 0) && batch[13].renderPpu === 1, 'renderPpu only on final frame');
  assert(helpers.buildArcadeFrameBatch({ framesPerTx: 0 }).length === 1, 'minimum 1 frame per request');
}

// (e) Two-view page structure: Signatures simulation + Tetris Mainnet arcade,
// no legacy drawer/modal/mode toggle, Compete… shorthand naming, full address intact.
{
  const html = readFileSync(resolve(here, '../docs/index.html'), 'utf8');
  const app = readFileSync(resolve(here, '../docs/app.js'), 'utf8');
  const css = readFileSync(resolve(here, '../docs/style.css'), 'utf8');
  const badShort = `Competes${String.fromCharCode(0x2026)}`;

  assert(html.includes('data-view="signatures"') && html.includes('data-view="tetris"'), 'view switch offers Signatures and Tetris');
  // Two-button dock: blue GitHub link (left), recessed Signatures/Tetris tabs (center), blue Lean proofs (right).
  assert(html.includes('id="viewSignaturesBtn"') && html.includes('id="viewTetrisBtn"'), 'two segmented dock view buttons present');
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
  assert(html.includes('style.css?v=32') && html.includes('app.js?v=56') && html.includes('viewer3d.js?v=22'), 'cache busters bumped');
  assert(html.includes('property="og:image" content="https://gameboy.hrmt.cc/og.png?v=2"') && html.includes('name="twitter:card" content="summary_large_image"'), 'OpenGraph and Twitter large image tags wired');
  assert(html.includes('content="100% on-chain GameBoy!"') && !html.includes('sign it on-chain'), 'human OpenGraph title and updated meta description');
  const ogBytes = readFileSync(resolve(here, '../docs/og.png'));
  assert(ogBytes[0] === 0x89 && ogBytes[1] === 0x50 && ogBytes.readUInt32BE(16) === 1200 && ogBytes.readUInt32BE(20) === 630, 'docs/og.png is a valid 1200x630 PNG');
  assert(html.includes('id="mobileGate"') && html.includes('Please open on desktop to try!'), 'desktop-only phone gate window present');
  assert(css.includes('--col-max-h') && css.includes('scrollbar-gutter: stable'), 'Tetris card bounded to controls bottom with scrollable tx feed');
  assert(app.includes("import('./viewer3d.js?v=22')"), 'viewer3d dynamic import cache buster bumped');
  assert(html.includes('Competes2zprAMzXTGK5m8UG7pC9Cx5pGUJTfHgUNhcA'), 'full 44-char sponsor address preserved');
  assert(html.includes('Compete…') && !html.includes(badShort), 'index.html uses Compete… shorthand only');

  // Restored Tetris cartridge slot on Signatures + real title screen + seated cartridge API.
  assert(html.includes('id="tetrisCartSlot"'), 'Tetris cartridge slot present under #cartGrid');
  assert(html.includes('id="cartGrid"') && html.indexOf('id="cartGrid"') < html.indexOf('id="tetrisCartSlot"'), 'Tetris cartridge slot follows #cartGrid');
  assert(html.includes('assets/carts/tetris.webp?v=5') && html.includes('Live on Solana · 5 arcade cabinets'), 'Tetris cartridge header strip present');
  assert(app.includes('assets/carts/${cart.id}.webp') && app.includes('TETRIS_CART'), 'Tetris cartridge card rendered from shared cart button');
  assert(app.includes('setSeatedCartridge') && app.includes('playCartridgeInsert') && app.includes('setActiveUse') && app.includes('notifyUserInput'), 'viewer3d instance API wired with feature checks');
  assert(app.includes('ensureTetrisTitlePreview') && app.includes('tetrisTitleFb') && app.includes("roms/gb_tetris.gb"), 'authentic Game Boy Tetris title preview helper present');
  assert(!app.includes('drawTetrisAttract'), 'fake purple attract poster deleted');
  assert(app.includes('Loading Tetris title screen on Solana…') && app.includes('queuedTitleStart'), 'queued Start during copyright countdown handled');
  assert(app.includes('bootedEarly ? maxFramesPerTx'), 'boot jumps straight to full 14-frame batches');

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
  assert(app.includes('async function loadLeaderboard({ silent = false } = {})'), 'silent leaderboard poll supported');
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
  assert(app.includes('Game over · Score ${score.toLocaleString') && app.includes("tag: 'FINAL'"), 'game over tx row wired');
  assert(app.includes('const TETRIS_TX_MAX_ROWS = 80'), 'tx feed capped at 80 rows');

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
  assert(app.includes("body: { cartId: 'tetris', displayName: name }"), 'boot posts cartId tetris + displayName');
  assert(app.includes("arcadeApi('release'"), 'Leave Cabinet calls POST /api/release');

  // Every getElementById in app.js must resolve to an element in index.html.
  const domIds = new Set([...html.matchAll(/\sid="([^"]+)"/g)].map((m) => m[1]));
  const usedIds = [...new Set([...app.matchAll(/getElementById\('([^']+)'\)/g)].map((m) => m[1]))];
  assert(usedIds.length > 30, `expected >30 DOM ids referenced, got ${usedIds.length}`);
  for (const id of usedIds) assert(domIds.has(id), `app.js getElementById('${id}') missing from index.html`);
}

console.log(`checks passed: ${passed}`);
console.log('PASS');
