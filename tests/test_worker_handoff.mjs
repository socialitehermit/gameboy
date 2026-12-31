// Proves the GameBoy state handoff for the Web Worker signing path is lossless.
// Plain Node, no dependencies. Run: node tests/test_worker_handoff.mjs
import { readFileSync } from 'node:fs';
import { fileURLToPath } from 'node:url';
import { dirname, resolve } from 'node:path';
import { GameBoy, BTN_A, BTN_UP, BTN_DOWN, BTN_LEFT, BTN_RIGHT, STATE_SIZE, OFF_WRAM } from '../docs/gb.js';
import { parseStateAccount } from '../docs/solana_gb.js';

const here = dirname(fileURLToPath(import.meta.url));
const romPath = resolve(here, '../docs/roms/signer_multi4.gb');
const rom = readFileSync(romPath);
const OFF_STATUS = OFF_WRAM; // 8320
const OFF_SIG = OFF_WRAM + 0x100;

function assert(cond, msg) {
  if (!cond) throw new Error(`ASSERT FAILED: ${msg}`);
}

function bootAndPassphrase() {
  const gb = new GameBoy(rom);
  const rc = gb.init();
  assert(rc === 0, `init rc=${rc}`);
  gb.stepFrame(0, 25000, 1);

  // Press A to reach the keyless passphrase prompt (0x50).
  gb.stepFrame(BTN_A, 20000, 1);
  gb.stepFrame(0, 5000, 1);
  assert(gb.state[OFF_STATUS] === 0x50, `after A expected status 0x50, got 0x${gb.state[OFF_STATUS].toString(16)}`);

  // Enter passphrase: UP, DOWN, LEFT, RIGHT; release only if not yet 0x51.
  for (const bit of [BTN_UP, BTN_DOWN, BTN_LEFT, BTN_RIGHT]) {
    gb.stepFrame(bit, 20000, 1);
    if (gb.state[OFF_STATUS] !== 0x51) {
      gb.stepFrame(0, 5000, 1);
    }
  }
  assert(gb.state[OFF_STATUS] === 0x51, `after passphrase expected status 0x51, got 0x${gb.state[OFF_STATUS].toString(16)}`);
  return gb;
}

function signToCompletion(gb) {
  let insns = 0;
  while (gb.state[OFF_STATUS] !== 0xa1) {
    const rc = gb.stepFrame(0, 600_000, 0);
    assert(rc === 0, `signing stepFrame rc=${rc}`);
    insns += 600_000;
    assert(insns <= 60_000_000, 'signing exceeded 60M instruction cap');
  }
  gb.stepFrame(0, 25000, 1);
  assert(gb.state[OFF_STATUS] === 0xa1, `after final frame expected status 0xa1, got 0x${gb.state[OFF_STATUS].toString(16)}`);
  return gb;
}

// (a) Reference: full run in one emulator instance.
const gbA = signToCompletion(bootAndPassphrase());

// (b) Handoff: reach 0x51, then transfer state into a fresh emulator and sign there.
const gbSrc = bootAndPassphrase();
const gbB = new GameBoy(rom);
gbB.state.set(gbSrc.state);
assert(gbB.view.buffer === gbB.state.buffer, 'fresh GameBoy view must point at its own state buffer');
signToCompletion(gbB);

// Compare all 22,560 bytes of final state.
assert(gbA.state.length === STATE_SIZE, `state length ${gbA.state.length} !== ${STATE_SIZE}`);
assert(gbB.state.length === STATE_SIZE, `state length ${gbB.state.length} !== ${STATE_SIZE}`);
let firstDiff = -1;
for (let i = 0; i < STATE_SIZE; i++) {
  if (gbA.state[i] !== gbB.state[i]) { firstDiff = i; break; }
}
assert(firstDiff === -1, `state mismatch at byte ${firstDiff}: ref=${gbA.state[firstDiff]} handoff=${gbB.state[firstDiff]}`);
assert(gbA.state[OFF_STATUS] === 0xa1, `ref status 0x${gbA.state[OFF_STATUS].toString(16)}`);
assert(gbB.state[OFF_STATUS] === 0xa1, `handoff status 0x${gbB.state[OFF_STATUS].toString(16)}`);

const sigA = gbA.state.slice(OFF_SIG, OFF_SIG + 64);
const sigB = gbB.state.slice(OFF_SIG, OFF_SIG + 64);
assert(Buffer.compare(sigA, sigB) === 0, '64-byte signature mismatch');
const parsedA = parseStateAccount(gbA.state);
assert(Buffer.compare(parsedA.sig, sigA) === 0, 'parseStateAccount signature offset mismatch');

console.log(`state bytes compared: ${STATE_SIZE}`);
console.log(`status: 0x${gbA.state[OFF_STATUS].toString(16)}`);
console.log(`signature[64]: ${Buffer.from(sigA).toString('hex')}`);
console.log('PASS');
