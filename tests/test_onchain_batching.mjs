// Proves RPC error handling and adaptive Tetris on-chain batching against real ROM frames.
// Plain Node, no dependencies. Run: node tests/test_onchain_batching.mjs
import { readFileSync } from 'node:fs';
import { fileURLToPath } from 'node:url';
import { dirname, resolve } from 'node:path';
import { SolanaRpc, parseStateAccount, STATE_SIZE } from '../docs/solana_gb.js';
import { GameBoy } from '../docs/gb.js';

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

console.log(`checks passed: ${passed}`);
console.log('PASS');
