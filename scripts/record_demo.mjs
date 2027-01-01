#!/usr/bin/env node
/**
 * Reproducible Playwright recording harness: a polished ~25-30s demo of playing
 * Tetris on the site in MAINNET mode against the local mock Solana RPC
 * (scripts/video_mock_rpc.mjs), captured at 1568x890 and encoded to H.264 MP4 +
 * VP9 WebM.
 *
 *   node scripts/record_demo.mjs [--out /tmp/gb_video] [--viewer 3d|lcd]
 *        [--txns captured.json] [--site ../docs] [--game-delay 55]
 *        [--warmup-extra 6] [--warmup-until 250] [--no-snapshot] [--no-encode]
 *
 * What it does:
 *   1. Snapshots docs/ to <out>/site (so concurrent edits to docs/ don't race the run)
 *      and applies the minimal recording patches in the snapshot only:
 *        - gb.js: VBlank idle-loop fast-forward requires an IO/HRAM read (fixes the
 *          Tetris title-screen delay-loop trap; see video_mock_rpc.mjs patchGbSource)
 *        - app.js: Tetris onchain config maxInsns=25000 (VBlank needs >= 16,416 insns)
 *        - index.html: CSP connect-src includes the deployment rpcUrl origin
 *        - viewer3d.js (--viewer 3d): antialias off for llvmpipe software GL
 *   2. Serves <out>/site over localhost and starts the mock RPC on 127.0.0.1.
 *   3. Launches Chromium (playwright-core; software GL via ANGLE/llvmpipe for speed),
 *      intercepts the deployment rpcUrl with page.route and forwards it to the mock,
 *      and injects a deterministic mock Phantom wallet via addInitScript.
 *   4. Drives the storyboard, capturing frames with CDP Page.startScreencast.
 *   5. Paces the captured frames to 30fps using their timestamps and encodes MP4 + WebM
 *      with ffmpeg into <out>/tetris_mainnet_demo.{mp4,webm}.
 *
 * --txns accepts an array of base58 signature strings, objects {sig|signature, kind?, cu?},
 * or the app's exported tx log ({txs:[...]}). Signatures are substituted in sendTransaction
 * order: fund, create StateAcct, boot, then game batches.
 */
import fs from 'node:fs';
import path from 'node:path';
import os from 'node:os';
import net from 'node:net';
import { spawn, execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { createMockRpcServer, patchGbSource, DEMO_WALLET_SEED, normalizeTxns } from './video_mock_rpc.mjs';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const REPO_ROOT = path.resolve(__dirname, '..');

const sleep = (ms) => new Promise((resolve) => setTimeout(resolve, ms));

function parseArgs(argv) {
  const args = {
    site: path.join(REPO_ROOT, 'docs'),
    out: '/tmp/gb_video',
    viewer: '3d',
    fps: 30,
    width: 1568,
    height: 890,
    dpr: 0.5,
    gameDelayMs: 45,
    warmupTxDelayMs: null,
    fundDelayMs: 450,
    initDelayMs: 350,
    bootDelayMs: 500,
    warmupExtra: 6,
    warmupUntil: 250,
    txnsFile: null,
    snapshot: true,
    encode: true,
    keepFrames: true,
    headed: false,
  };
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i];
    const next = () => argv[++i];
    if (a === '--site') args.site = path.resolve(next());
    else if (a === '--out') args.out = path.resolve(next());
    else if (a === '--viewer') args.viewer = next();
    else if (a === '--fps') args.fps = Number(next());
    else if (a === '--width') args.width = Number(next());
    else if (a === '--height') args.height = Number(next());
    else if (a === '--dpr') args.dpr = Number(next());
    else if (a === '--game-delay') args.gameDelayMs = Number(next());
    else if (a === '--fund-delay') args.fundDelayMs = Number(next());
    else if (a === '--init-delay') args.initDelayMs = Number(next());
    else if (a === '--boot-delay') args.bootDelayMs = Number(next());
    else if (a === '--warmup-extra') args.warmupExtra = Number(next());
    else if (a === '--warmup-until') args.warmupUntil = Number(next());
    else if (a === '--txns') args.txnsFile = path.resolve(next());
    else if (a === '--no-snapshot') args.snapshot = false;
    else if (a === '--no-encode') args.encode = false;
    else if (a === '--drop-frames') args.keepFrames = false;
    else if (a === '--headed') args.headed = true;
    else if (a === '--help' || a === '-h') {
      console.log(`Usage: node scripts/record_demo.mjs [options]
  --site <dir>          docs directory to snapshot (default ../docs)
  --out <dir>           output directory (default /tmp/gb_video)
  --viewer 3d|lcd       use the 3D Chromatic viewer (default) or the flat LCD fallback
  --txns <file>         substitute captured mainnet signatures in sendTransaction order
  --game-delay <ms>     mock sendTransaction delay for game batches (default 55)
  --warmup-extra <n>    extra game frames per tx until --warmup-until (default 6; 0 disables)
  --warmup-until <f>    frameCount at which warmup ends (default 250)
  --no-snapshot         reuse <out>/site instead of re-copying --site
  --no-encode           record frames only
  --drop-frames         delete raw frames after encoding
  --headed              run Chromium headed (needs DISPLAY) instead of headless`);
      process.exit(0);
    }
  }
  if (!['3d', 'lcd'].includes(args.viewer)) throw new Error('--viewer must be 3d or lcd');
  return args;
}

function log(msg) {
  console.log(`[record] ${msg}`);
}

function redact(text, rpcUrl) {
  if (!text) return text;
  let out = String(text);
  if (rpcUrl) out = out.split(rpcUrl).join('<rpcUrl>');
  return out;
}

async function prepareSite(srcDir, siteDir, viewer, rpcUrlOverride) {
  if (!fs.existsSync(path.join(srcDir, 'index.html'))) throw new Error(`docs directory not found: ${srcDir}`);
  fs.rmSync(siteDir, { recursive: true, force: true });
  fs.cpSync(srcDir, siteDir, { recursive: true });

  // app.js: Tetris onchain config needs maxInsns >= 16416 for VBlank to fire.
  const appPath = path.join(siteDir, 'app.js');
  let app = fs.readFileSync(appPath, 'utf8');
  app = app.replace(
    /(id: 'tetris'[^\n]*?onchain:\s*)\{[^}]*\}/,
    '$1{ framesPerTx: 16, maxInsns: 17000, cuLimit: 1400000 }',
  );
  fs.writeFileSync(appPath, app);

  // gb.js: mark IO/HRAM reads + require them for the VBlank idle-loop fast-forward.
  const gbPath = path.join(siteDir, 'gb.js');
  fs.writeFileSync(gbPath, patchGbSource(fs.readFileSync(gbPath, 'utf8')));

  const deployment = JSON.parse(fs.readFileSync(path.join(siteDir, 'deployment.json'), 'utf8'));
  const rpcUrl = rpcUrlOverride || deployment.rpcUrl;
  const rpcOrigin = new URL(rpcUrl).origin;

  // index.html: make sure CSP connect-src allows the deployment RPC origin.
  const htmlPath = path.join(siteDir, 'index.html');
  let html = fs.readFileSync(htmlPath, 'utf8');
  html = html.replace(/connect-src ([^;"]+)/, (match, list) => {
    const allowed = list.split(/\s+/);
    if (allowed.includes(rpcOrigin)) return match;
    return `connect-src ${list} ${rpcOrigin}`;
  });
  fs.writeFileSync(htmlPath, html);

  if (viewer === '3d') {
    const viewerPath = path.join(siteDir, 'viewer3d.js');
    let v = fs.readFileSync(viewerPath, 'utf8');
    v = v.replace('antialias: true', 'antialias: false');
    fs.writeFileSync(viewerPath, v);
  } else {
    // LCD mode: skip WebGL entirely and use the app's built-in flat LCD fallback.
    const appPath2 = path.join(siteDir, 'app.js');
    let a2 = fs.readFileSync(appPath2, 'utf8');
    a2 = a2.replace(
      'async function initViewer3D() {',
      'async function initViewer3D() {\n  stage3d.hidden = true;\n  lcdFallback.hidden = false;\n  return;',
    );
    fs.writeFileSync(appPath2, a2);
    const htmlPath2 = path.join(siteDir, 'index.html');
    fs.writeFileSync(htmlPath2, fs.readFileSync(htmlPath2, 'utf8').replace(/^\s*<link rel="modulepreload" href="viewer3d\.js[^>]*>\s*$/m, ''));
  }

  return { deployment, rpcUrl, rpcOrigin, rpcHost: new URL(rpcUrl).hostname };
}

async function getFreePort() {
  return await new Promise((resolve, reject) => {
    const srv = net.createServer();
    srv.once('error', reject);
    srv.listen(0, '127.0.0.1', () => {
      const port = srv.address().port;
      srv.close(() => resolve(port));
    });
  });
}

async function startStaticServer(siteDir) {
  const port = await getFreePort();
  const child = spawn('python3', ['-m', 'http.server', String(port), '--bind', '127.0.0.1'], {
    cwd: siteDir,
    stdio: ['ignore', 'ignore', 'pipe'],
  });
  let stderr = '';
  child.stderr.on('data', (d) => { stderr += d.toString(); });
  const url = `http://127.0.0.1:${port}`;
  const deadline = Date.now() + 10000;
  while (Date.now() < deadline) {
    try {
      const res = await fetch(`${url}/index.html`);
      if (res.ok) return { url, port, child, close: () => { try { child.kill('SIGTERM'); } catch {} } };
    } catch { /* not ready yet */ }
    await sleep(100);
  }
  try { child.kill('SIGKILL'); } catch {}
  throw new Error(`static server did not start: ${stderr.slice(0, 300)}`);
}

async function loadPlaywright() {
  const candidates = [
    process.env.PLAYWRIGHT_CORE,
    'playwright-core',
    'playwright-core',
  ].filter(Boolean);
  let lastErr;
  for (const c of candidates) {
    try { return await import(c); } catch (err) { lastErr = err; }
  }
  throw new Error(`playwright-core not found (tried ${candidates.join(', ')}): ${lastErr?.message}`);
}

function findChromiumExecutable() {
  const env = process.env.CHROMIUM_PATH;
  if (env && fs.existsSync(env)) return env;
  const root = path.join(os.homedir(), '.cache', 'ms-playwright');
  if (!fs.existsSync(root)) return undefined;
  const dirs = fs.readdirSync(root)
    .filter((d) => /^chromium-\d+$/.test(d))
    .sort((a, b) => Number(b.split('-')[1]) - Number(a.split('-')[1]));
  for (const d of dirs) {
    const p = path.join(root, d, 'chrome-linux64', 'chrome');
    if (fs.existsSync(p)) return p;
  }
  return undefined;
}

function walletInitScript({ seed, rpcUrl }) {
  const fn = ({ seedBytes, rpcUrl: rpc }) => {
    const PKCS8_PREFIX = [0x30, 0x2e, 0x02, 0x01, 0x00, 0x30, 0x05, 0x06, 0x03, 0x2b, 0x65, 0x70, 0x04, 0x22, 0x04, 0x20];
    const B58 = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz';
    function b58encode(bytes) {
      if (!bytes.length) return '';
      const digits = [0];
      for (let i = 0; i < bytes.length; i++) {
        let carry = bytes[i];
        for (let j = 0; j < digits.length; j++) {
          carry += digits[j] << 8;
          digits[j] = carry % 58;
          carry = (carry / 58) | 0;
        }
        while (carry > 0) { digits.push(carry % 58); carry = (carry / 58) | 0; }
      }
      if (digits.length === 1 && digits[0] === 0) digits.pop();
      let out = '';
      for (let i = 0; i < bytes.length && bytes[i] === 0; i++) out += '1';
      for (let i = digits.length - 1; i >= 0; i--) out += B58[digits[i]];
      return out;
    }
    function b64urlToBytes(s) {
      let b64 = s.replace(/-/g, '+').replace(/_/g, '/');
      while (b64.length % 4) b64 += '=';
      const bin = atob(b64);
      const out = new Uint8Array(bin.length);
      for (let i = 0; i < bin.length; i++) out[i] = bin.charCodeAt(i);
      return out;
    }
    let privateKey = null;
    let pubkey = null;
    const ready = (async () => {
      const pkcs8 = new Uint8Array(PKCS8_PREFIX.length + seedBytes.length);
      pkcs8.set(PKCS8_PREFIX, 0);
      pkcs8.set(seedBytes, PKCS8_PREFIX.length);
      privateKey = await crypto.subtle.importKey('pkcs8', pkcs8, { name: 'Ed25519' }, true, ['sign']);
      const jwk = await crypto.subtle.exportKey('jwk', privateKey);
      pubkey = b58encode(b64urlToBytes(jwk.x));
    })();
    const publicKey = { toBase58: () => pubkey, toString: () => pubkey, toJSON: () => pubkey };
    const provider = {
      isPhantom: true,
      publicKey,
      isConnected: true,
      connect: async () => { await ready; return { publicKey }; },
      disconnect: async () => {},
      on: () => {}, off: () => {}, once: () => {}, removeListener: () => {},
      signMessage: async (msg) => {
        await ready;
        const bytes = msg instanceof Uint8Array ? msg : new TextEncoder().encode(String(msg));
        const sig = await crypto.subtle.sign('Ed25519', privateKey, bytes);
        return { signature: new Uint8Array(sig), publicKey };
      },
      signAndSendTransaction: async (tx) => {
        await ready;
        const message = tx.serializeMessage();
        const wire = new Uint8Array(1 + 64 + message.length);
        wire[0] = 1;
        wire.set(message, 65);
        let bin = '';
        for (let i = 0; i < wire.length; i++) bin += String.fromCharCode(wire[i]);
        const b64 = btoa(bin);
        const res = await fetch(rpc, {
          method: 'POST',
          headers: { 'Content-Type': 'application/json' },
          body: JSON.stringify({ jsonrpc: '2.0', id: 1, method: 'sendTransaction', params: [b64, { encoding: 'base64', preflightCommitment: 'confirmed' }] }),
        });
        const json = await res.json();
        if (json.error) throw new Error(json.error.message || 'sendTransaction failed');
        return { signature: json.result, publicKey };
      },
    };
    window.phantom = { solana: provider };
    window.solana = provider;
  };
  return `(${fn.toString()})(${JSON.stringify({ seedBytes: Array.from(seed), rpcUrl })});`;
}

function buildSequence(frames, fps) {
  // frames: [{file, ts}] with ts in epoch seconds. Produce a 30fps tick list.
  const seqDir = path.join(path.dirname(frames[0].file), 'seq');
  fs.rmSync(seqDir, { recursive: true, force: true });
  fs.mkdirSync(seqDir, { recursive: true });
  const first = frames[0].ts;
  const gaps = [];
  for (let i = 1; i < frames.length; i++) {
    const d = frames[i].ts - frames[i - 1].ts;
    if (d > 0 && d < 5) gaps.push(d);
  }
  gaps.sort((a, b) => a - b);
  const medianGap = gaps.length ? gaps[Math.floor(gaps.length / 2)] : 1 / fps;
  const span = frames[frames.length - 1].ts - first + medianGap;
  const duration = Math.max(0.1, span);
  const ticks = Math.max(1, Math.round(duration * fps));
  let fi = 0;
  for (let t = 0; t < ticks; t++) {
    const target = first + t / fps;
    while (fi + 1 < frames.length && frames[fi + 1].ts <= target) fi++;
    const link = path.join(seqDir, `f_${String(t).padStart(6, '0')}.jpg`);
    fs.symlinkSync(path.resolve(frames[fi].file), link);
  }
  return { seqDir, ticks, duration: ticks / fps, medianGap };
}

function encodeVideos({ seqDir, outDir, fps, width, height, duration }) {
  const mp4 = path.join(outDir, 'tetris_mainnet_demo.mp4');
  const webm = path.join(outDir, 'tetris_mainnet_demo.webm');
  const fadeOutStart = Math.max(0, duration - 0.45).toFixed(2);
  const vf = `scale=${width}:${height}:flags=lanczos,format=yuv420p,fade=t=in:st=0:d=0.35,fade=t=out:st=${fadeOutStart}:d=0.45`;
  const input = ['-y', '-loglevel', 'error', '-framerate', String(fps), '-i', path.join(seqDir, 'f_%06d.jpg')];
  execFileSync('ffmpeg', [
    ...input,
    '-vf', vf,
    '-c:v', 'libx264', '-preset', 'medium', '-crf', '18',
    '-pix_fmt', 'yuv420p', '-movflags', '+faststart', '-r', String(fps), '-an', mp4,
  ], { stdio: ['ignore', 'inherit', 'inherit'] });
  execFileSync('ffmpeg', [
    ...input,
    '-vf', vf,
    '-c:v', 'libvpx-vp9', '-b:v', '0', '-crf', '33', '-row-mt', '1', '-deadline', 'good', '-cpu-used', '2',
    '-pix_fmt', 'yuv420p', '-r', String(fps), '-an', webm,
  ], { stdio: ['ignore', 'inherit', 'inherit'] });
  return { mp4, webm };
}

async function main() {
  const args = parseArgs(process.argv.slice(2));
  const outDir = args.out;
  const siteDir = path.join(outDir, 'site');
  const framesDir = path.join(outDir, 'frames');
  fs.mkdirSync(outDir, { recursive: true });
  fs.rmSync(framesDir, { recursive: true, force: true });
  fs.mkdirSync(framesDir, { recursive: true });

  let txns = [];
  if (args.txnsFile) {
    txns = normalizeTxns(JSON.parse(fs.readFileSync(args.txnsFile, 'utf8')));
    log(`loaded ${txns.length} captured signature(s) from ${args.txnsFile}`);
  }

  let siteInfo;
  if (!args.snapshot && fs.existsSync(path.join(siteDir, 'index.html'))) {
    const deployment = JSON.parse(fs.readFileSync(path.join(siteDir, 'deployment.json'), 'utf8'));
    siteInfo = {
      deployment,
      rpcUrl: deployment.rpcUrl,
      rpcHost: new URL(deployment.rpcUrl).hostname,
    };
  } else {
    siteInfo = await prepareSite(args.site, siteDir, args.viewer);
  }
  const { deployment, rpcUrl, rpcHost } = siteInfo;
  log(`snapshot ready at ${siteDir} (viewer=${args.viewer}, rpc host=${rpcHost})`);

  const staticServer = await startStaticServer(siteDir);
  const mock = await createMockRpcServer({
    siteDir,
    txns,
    gameTxDelayMs: args.gameDelayMs,
    warmupTxDelayMs: args.warmupTxDelayMs ?? args.gameDelayMs,
    fundTxDelayMs: args.fundDelayMs,
    initTxDelayMs: args.initDelayMs,
    bootTxDelayMs: args.bootDelayMs,
    warmupExtraFrames: args.warmupExtra,
    warmupUntilFrame: args.warmupUntil,
    log: (m) => { if (!m.startsWith('tx#')) log(`mock: ${m}`); },
  });
  log(`static server ${staticServer.url}, mock RPC ${mock.url}`);

  const { chromium } = await loadPlaywright();
  const executablePath = findChromiumExecutable();
  log(`chromium: ${executablePath || '(playwright default)'}`);
  const browser = await chromium.launch({
    headless: !args.headed,
    executablePath,
    args: [
      '--use-gl=angle', '--use-angle=gl', '--ignore-gpu-blocklist', '--hide-scrollbars',
      '--mute-audio', '--disable-background-timer-throttling', '--disable-backgrounding-occluded-windows',
      '--disable-renderer-backgrounding', '--force-color-profile=srgb',
    ],
    env: { ...process.env, LIBGL_ALWAYS_SOFTWARE: '1', LP_NUM_THREADS: String(os.cpus().length) },
  });
  const context = await browser.newContext({
    viewport: { width: args.width, height: args.height },
    deviceScaleFactor: 1,
    locale: 'en-US',
    timezoneId: 'UTC',
  });
  const page = await context.newPage();

  const consoleErrors = [];
  const pageErrors = [];
  const failedRequests = [];
  page.on('console', (msg) => {
    if (msg.type() === 'error') consoleErrors.push(redact(msg.text(), rpcUrl));
  });
  page.on('pageerror', (err) => pageErrors.push(redact(err?.stack || err?.message || err, rpcUrl)));
  page.on('requestfailed', (req) => {
    const u = req.url();
    if (u.startsWith(staticServer.url) || u.includes(rpcHost)) {
      failedRequests.push(`${req.method()} ${redact(u, rpcUrl)} ${req.failure()?.errorText || ''}`);
    }
  });

  // Mock Phantom wallet + deterministic demo key.
  await context.addInitScript(walletInitScript({ seed: DEMO_WALLET_SEED, rpcUrl }));
  if (args.viewer === '3d') {
    // Render the WebGL canvas at reduced backing-store resolution for software GL; layout is unchanged.
    await context.addInitScript((dpr) => {
      Object.defineProperty(window, 'devicePixelRatio', { get: () => dpr, configurable: true });
    }, args.dpr);
  }

  // Intercept the deployment RPC URL and forward to the local mock RPC.
  const corsHeaders = {
    'access-control-allow-origin': '*',
    'access-control-allow-headers': 'content-type',
    'access-control-allow-methods': 'POST, GET, OPTIONS',
    'content-type': 'application/json',
  };
  await context.route((url) => url.hostname === rpcHost, async (route) => {
    const req = route.request();
    if (req.method() === 'OPTIONS') {
      await route.fulfill({ status: 204, headers: corsHeaders, body: '' });
      return;
    }
    try {
      const res = await fetch(mock.url, {
        method: 'POST',
        headers: { 'content-type': 'application/json' },
        body: req.postData() || '',
      });
      const text = await res.text();
      await route.fulfill({ status: 200, headers: corsHeaders, body: text });
    } catch (err) {
      await route.fulfill({ status: 500, headers: corsHeaders, body: JSON.stringify({ jsonrpc: '2.0', id: null, error: { code: -32000, message: String(err) } }) });
    }
  });
  // LCD mode: the snapshot's app.js skips the 3D viewer and its modulepreload was removed,
  // so the app uses its built-in flat LCD fallback without any failed requests.

  // ---- load page -----------------------------------------------------------
  await page.goto(`${staticServer.url}/`, { waitUntil: 'domcontentloaded', timeout: 30000 });
  if (args.viewer === '3d') {
    await page.waitForSelector('#stage3d.ready', { timeout: 30000 });
  } else {
    await page.waitForSelector('#lcdFallback:not([hidden])', { timeout: 15000 }).catch(() => {});
  }
  await page.evaluate(() => document.fonts?.ready);
  await sleep(500);

  const layout = await page.evaluate(() => ({
    sw: document.documentElement.scrollWidth, cw: document.documentElement.clientWidth,
    sh: document.documentElement.scrollHeight, ch: document.documentElement.clientHeight,
    mode: document.getElementById('modeSwitchBtn')?.dataset.mode,
    chain: document.getElementById('chainLabel')?.textContent,
  }));
  log(`loaded: mode=${layout.mode} chain=${layout.chain} scroll=${layout.sw}x${layout.sh} client=${layout.cw}x${layout.ch}`);
  if (layout.sw > layout.cw || layout.sh > layout.ch) {
    throw new Error(`layout overflows viewport: ${layout.sw}x${layout.sh} > ${layout.cw}x${layout.ch}`);
  }

  // ---- recording -----------------------------------------------------------
  const cdp = await context.newCDPSession(page);
  const frames = [];
  let writes = [];
  cdp.on('Page.screencastFrame', (f) => {
    const idx = frames.length;
    const file = path.join(framesDir, `frame_${String(idx).padStart(6, '0')}.jpg`);
    frames.push({ file, ts: f.metadata.timestamp });
    writes.push(fs.promises.writeFile(file, Buffer.from(f.data, 'base64')));
    cdp.send('Page.screencastFrameAck', { sessionId: f.sessionId }).catch(() => {});
  });
  await cdp.send('Page.startScreencast', { format: 'jpeg', quality: 90, maxWidth: args.width, maxHeight: args.height, everyNthFrame: 1 });
  const recordStart = Date.now();

  // ---- helpers -------------------------------------------------------------
  const status = async () => (await fetch(`${mock.url}debug/status`)).json();
  async function waitUntil(pred, timeoutMs, label) {
    const t0 = Date.now();
    let last;
    while (Date.now() - t0 < timeoutMs) {
      last = await status();
      if (pred(last)) return last;
      await sleep(10);
    }
    throw new Error(`timed out waiting for ${label} (status: ${JSON.stringify(last)})`);
  }
  async function waitGameFrames(n, timeoutMs = 15000) {
    const s0 = await status();
    return waitUntil((s) => s.frameCount >= s0.frameCount + n, timeoutMs, `${n} game frames`);
  }
  async function keyHold(code, frames) {
    await page.keyboard.down(code);
    try {
      if (frames > 0) await waitGameFrames(frames);
      else await sleep(70);
    } finally {
      await page.keyboard.up(code);
    }
  }
  async function keyTap(code) { await keyHold(code, 6); }
  async function waitTxRows(pred, timeoutMs, label) {
    const t0 = Date.now();
    let rows = [];
    while (Date.now() - t0 < timeoutMs) {
      rows = await page.locator('#txFeed .tx-row').allTextContents();
      if (pred(rows)) return rows;
      await sleep(60);
    }
    throw new Error(`timed out waiting for ${label}; rows=${JSON.stringify(rows)}`);
  }
  async function sessionMessage() {
    try { return await page.locator('#sessionMsg').textContent(); } catch { return ''; }
  }
  const t0 = Date.now();
  const mark = (label) => log(`t=${((Date.now() - t0) / 1000).toFixed(1)}s ${label}`);

  // ---- storyboard ----------------------------------------------------------
  mark('home (Simulate)');
  await sleep(900);

  mark('click Tetris cartridge (Simulate insert + sim loop)');
  await page.click('.cart-btn[data-id="tetris"]');
  await waitTxRows((rows) => rows.some((r) => /Boot Tetris/.test(r) && /SIM/.test(r)), 10000, 'Simulate boot row');
  await sleep(1800);

  mark('toggle Mainnet (session drawer)');
  await page.click('#modeSwitchBtn');
  await page.waitForSelector('#sessionDrawer:not([hidden])', { timeout: 6000 });
  await sleep(1250);

  mark('connect Phantom + fund + create StateAcct + boot');
  await page.click('#fundWalletBtn');
  try {
    await page.waitForSelector('#sessionDrawer', { state: 'hidden', timeout: 30000 });
  } catch (err) {
    throw new Error(`funding flow did not finish: sessionMsg=${JSON.stringify(await sessionMessage())}`);
  }
  await waitTxRows((rows) => rows.some((r) => /Boot Tetris/.test(r) && /CONFIRMED/.test(r)), 15000, 'Mainnet boot row');
  await waitTxRows((rows) => rows.some((r) => /LIVE/.test(r)), 10000, 'LIVE game row');
  mark(`Mainnet booted (frame=${(await status()).frameCount}, txns=${(await status()).txCount})`);
  await sleep(400);

  mark('copyright screen');
  await waitUntil((s) => s.frameCount >= 272, 12000, 'copyright ready frame');
  await sleep(500);

  mark('START -> title');
  let f0 = (await status()).frameCount;
  await keyTap('Enter');
  await waitUntil((s) => s.frameCount >= f0 + 12, 8000, 'title screen');
  await sleep(950);

  mark('START -> GAME TYPE / MUSIC menu');
  f0 = (await status()).frameCount;
  await keyTap('Enter');
  await waitUntil((s) => s.frameCount >= f0 + 30, 8000, 'menu settled');
  await sleep(900);

  mark('START -> LEVEL select');
  f0 = (await status()).frameCount;
  await keyTap('Enter');
  await waitUntil((s) => s.frameCount >= f0 + 30, 8000, 'level select settled');
  await sleep(600);

  mark('RIGHT (level 1) + A -> start game');
  await keyTap('ArrowRight');
  await waitGameFrames(6);
  await sleep(400);
  f0 = (await status()).frameCount;
  await keyTap('KeyZ');
  await waitUntil((s) => s.frameCount >= f0 + 36, 8000, 'game screen');
  await sleep(600);
  mark(`game started (frame=${(await status()).frameCount})`);

  // Gameplay: 1 tx = 6 game frames. Each op is [key or null, gameFrames].
  const TX = 6;
  const ops = [
    ['ArrowLeft', 1], ['KeyZ', 1], ['ArrowRight', 1], ['ArrowDown', 2], [null, 1],
    ['ArrowRight', 2], ['KeyZ', 1], ['ArrowDown', 3], [null, 1],
    ['ArrowLeft', 2], ['KeyZ', 1], ['ArrowLeft', 1], ['ArrowDown', 3], [null, 1],
    ['ArrowRight', 1], ['KeyZ', 1], ['ArrowDown', 2], [null, 1],
    ['ArrowLeft', 2], ['KeyZ', 1], ['ArrowDown', 3], [null, 1],
    ['KeyZ', 1], ['ArrowRight', 2], ['ArrowDown', 3], [null, 1],
    ['ArrowLeft', 2], ['KeyZ', 1], ['ArrowLeft', 1], ['ArrowDown', 3], [null, 1],
    ['ArrowRight', 1], ['KeyZ', 1], ['ArrowDown', 3], [null, 1],
    ['ArrowLeft', 2], ['KeyZ', 1], ['ArrowDown', 2], [null, 1],
    ['ArrowRight', 2], ['KeyZ', 1], ['ArrowDown', 3], [null, 1],
    ['ArrowRight', 2], ['KeyZ', 1], ['ArrowRight', 1], ['ArrowDown', 3], [null, 1],
    ['KeyZ', 1], ['ArrowLeft', 2], ['ArrowDown', 3], [null, 1],
    ['ArrowLeft', 3], ['KeyZ', 1], ['ArrowDown', 3], [null, 1],
    ['ArrowRight', 1], ['KeyZ', 1], ['ArrowRight', 1], ['ArrowDown', 3], [null, 1],
    ['KeyZ', 2], ['ArrowLeft', 1], ['ArrowDown', 3], [null, 1],
    ['ArrowRight', 1], ['KeyZ', 1], ['ArrowRight', 2], ['ArrowDown', 3], [null, 1],
    ['KeyZ', 1], ['ArrowLeft', 3], ['ArrowDown', 3], [null, 1],
    ['KeyZ', 1], ['ArrowRight', 2], ['ArrowDown', 3], [null, 1],
    ['KeyZ', 1], ['ArrowLeft', 1], ['ArrowDown', 3], [null, 2],
  ];
  mark(`playing (${ops.reduce((n, [, t]) => n + t, 0)} txs)`);
  for (const [code, txs] of ops) {
    if (code) await keyHold(code, txs * TX);
    else await waitGameFrames(txs * TX);
  }
  await sleep(250);

  mark('Lean proofs modal');
  await page.click('#openProofsBtn');
  await page.waitForSelector('#proofsModal:not([hidden])', { timeout: 4000 });
  await sleep(1600);
  await page.click('#closeProofsBtn');
  await page.waitForSelector('#proofsModal', { state: 'hidden', timeout: 4000 });
  await sleep(500);

  mark('ending on LIVE game + tx feed');
  await sleep(1100);

  // ---- stop recording ------------------------------------------------------
  const wallDuration = (Date.now() - recordStart) / 1000;
  await cdp.send('Page.stopScreencast').catch(() => {});
  await Promise.all(writes);
  writes = [];

  const finalStatus = await status();
  const finalLayout = await page.evaluate(() => ({
    sw: document.documentElement.scrollWidth, cw: document.documentElement.clientWidth,
    sh: document.documentElement.scrollHeight, ch: document.documentElement.clientHeight,
    chain: document.getElementById('chainLabel')?.textContent,
    mStatus: document.getElementById('mStatus')?.textContent,
    mPage: document.getElementById('mPage')?.textContent,
    mCu: document.getElementById('mCu')?.textContent,
    rows: Array.from(document.querySelectorAll('#txFeed .tx-row')).slice(0, 6).map((r) => r.textContent.replace(/\s+/g, ' ').trim()),
  }));
  const mockLog = await (await fetch(`${mock.url}debug/log`)).json();

  log(`captured ${frames.length} frames over ${wallDuration.toFixed(1)}s wall`);
  log(`final: chain=${finalLayout.chain} status=${finalLayout.mStatus} frame=${finalLayout.mPage} cu=${finalLayout.mCu} mockFrame=${finalStatus.frameCount} txCount=${finalStatus.txCount} gameTx=${finalStatus.gameTxCount}`);
  log(`tx rows: ${JSON.stringify(finalLayout.rows)}`);
  if (consoleErrors.length || pageErrors.length) {
    log(`console errors: ${JSON.stringify(consoleErrors.slice(0, 5))}`);
    log(`page errors: ${JSON.stringify(pageErrors.slice(0, 5))}`);
  } else {
    log('no console/page errors');
  }
  if (failedRequests.length) log(`failed requests: ${JSON.stringify(failedRequests.slice(0, 5))}`);
  const substituted = mockLog.txLog.filter((e) => e.substituted);
  if (txns.length) {
    log(`captured signature substitutions: ${substituted.length}/${txns.length} (${substituted.map((e) => `${e.kind}:${e.sig.slice(0, 6)}…`).join(', ')})`);
  }

  await browser.close();
  await mock.close();
  staticServer.close();

  // ---- encode --------------------------------------------------------------
  let outputs = {};
  if (args.encode && frames.length) {
    const seq = buildSequence(frames, args.fps);
    log(`encoding ${seq.ticks} ticks (${seq.duration.toFixed(2)}s @ ${args.fps}fps) from ${frames.length} captured frames (median gap ${(seq.medianGap * 1000).toFixed(1)}ms)`);
    outputs = encodeVideos({ seqDir: seq.seqDir, outDir, fps: args.fps, width: args.width, height: args.height, duration: seq.duration });
    log(`wrote ${outputs.mp4}`);
    log(`wrote ${outputs.webm}`);
    if (!args.keepFrames) fs.rmSync(framesDir, { recursive: true, force: true });
  }
  const summary = {
    outDir,
    siteDir,
    viewer: args.viewer,
    capturedFrames: frames.length,
    wallDuration: Number(wallDuration.toFixed(2)),
    ...outputs,
    consoleErrors,
    pageErrors,
    failedRequests,
    finalStatus,
    finalLayout,
    txLog: mockLog.txLog,
    txnEntries: mockLog.txnEntries,
    substitutedCount: substituted.length,
  };
  fs.writeFileSync(path.join(outDir, 'recording_report.json'), JSON.stringify(summary, null, 2));
  log(`report: ${path.join(outDir, 'recording_report.json')}`);
  if (consoleErrors.length || pageErrors.length) process.exitCode = 2;
}

main().catch((err) => {
  console.error(`[record] FAILED: ${err?.stack || err}`);
  process.exit(1);
});
