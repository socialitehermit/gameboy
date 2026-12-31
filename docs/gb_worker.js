// Module Web Worker for the local Simulate-mode Ed25519 signing run.
// The LR35902 signing loop (~40M insns) runs here so main-thread rendering
// (three.js viewer, canvas) cannot starve it. Protocol:
//   in : { type: 'sign', rom: Uint8Array, state: Uint8Array }
//   out: { type: 'progress', totalInsns }
//        { type: 'error', message }
//        { type: 'done', state: Uint8Array, elapsedMs }
import { GameBoy, OFF_WRAM } from './gb.js?v=1';

const OFF_STATUS = OFF_WRAM; // 8320
const SIGNED_STATUS = 0xa1;
const CHUNK_INSNS = 600_000;
const FINAL_INSNS = 25_000;
const MAX_INSNS = 60_000_000;
const PROGRESS_INTERVAL_MS = 50;

self.onmessage = (ev) => {
  const msg = ev.data;
  if (!msg || msg.type !== 'sign') return;

  const t0 = performance.now();
  try {
    const gb = new GameBoy(msg.rom);
    gb.state.set(msg.state);
    const insnsStart = gb.getTotalInsns();
    let lastProgress = -Infinity;

    while (gb.state[OFF_STATUS] !== SIGNED_STATUS) {
      const rc = gb.stepFrame(0, CHUNK_INSNS, 0);
      if (rc !== 0) {
        self.postMessage({ type: 'error', message: `LR35902 signing error (code ${rc})` });
        return;
      }
      const totalInsns = gb.getTotalInsns();
      const executed = totalInsns - insnsStart;
      if (gb.state[OFF_STATUS] !== SIGNED_STATUS && executed > MAX_INSNS) {
        self.postMessage({
          type: 'error',
          message: `LR35902 signing exceeded ${MAX_INSNS.toLocaleString()} instruction cap (status 0x${gb.state[OFF_STATUS].toString(16)})`,
        });
        return;
      }
      const now = performance.now();
      if (now - lastProgress >= PROGRESS_INTERVAL_MS) {
        lastProgress = now;
        self.postMessage({ type: 'progress', totalInsns });
      }
    }

    const rcFinal = gb.stepFrame(0, FINAL_INSNS, 1);
    if (rcFinal !== 0) {
      self.postMessage({ type: 'error', message: `LR35902 signing error (code ${rcFinal})` });
      return;
    }

    const outState = gb.state.slice();
    self.postMessage(
      { type: 'done', state: outState, elapsedMs: performance.now() - t0 },
      [outState.buffer],
    );
  } catch (err) {
    self.postMessage({ type: 'error', message: err?.message || String(err) });
  }
};
