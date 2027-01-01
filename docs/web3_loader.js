// Loads the pinned, same-origin @solana/web3.js 1.98.0 IIFE once and returns the `solanaWeb3` global.
// The file's SHA-256 is verified before execution, and the loader can retry after transient failures.
const SCRIPT_URL = new URL('./vendor/solana-web3.js-1.98.0.iife.min.js', import.meta.url).href;
const SCRIPT_SHA256 = '89c3d6c27cae93882d78153ef7f23c8d50f53f5e3f0b72666bb909c6a4dc9fac';
let pending = null;

// The browser IIFE's bigint layout helper references a global `Buffer` (Buffer.from(hex, 'hex'))
// that the bundle's internal polyfill doesn't export. Provide a small compatible global first.
function ensureBufferPolyfill() {
  if (globalThis.Buffer) return;
  class PolyBuffer extends Uint8Array {
    static from(value, encoding) {
      if (typeof value === 'string') {
        if (encoding === 'hex') {
          if (value.length % 2 !== 0 || /[^0-9a-fA-F]/.test(value)) {
            throw new TypeError('Invalid hex string');
          }
          const out = new PolyBuffer(value.length / 2);
          for (let i = 0; i < out.length; i++) out[i] = parseInt(value.slice(i * 2, i * 2 + 2), 16);
          return out;
        }
        if (encoding === 'base64') {
          const bin = atob(value);
          const out = new PolyBuffer(bin.length);
          for (let i = 0; i < bin.length; i++) out[i] = bin.charCodeAt(i);
          return out;
        }
        return new PolyBuffer(new TextEncoder().encode(value));
      }
      if (value instanceof ArrayBuffer) return new PolyBuffer(new Uint8Array(value));
      if (ArrayBuffer.isView(value)) {
        return new PolyBuffer(new Uint8Array(value.buffer, value.byteOffset, value.byteLength));
      }
      if (Array.isArray(value)) return new PolyBuffer(value);
      return new PolyBuffer(value || 0);
    }
    static alloc(size) { return new PolyBuffer(size); }
    static allocUnsafe(size) { return new PolyBuffer(size); }
    static concat(list, total) {
      const len = total ?? list.reduce((n, b) => n + b.length, 0);
      const out = new PolyBuffer(len);
      let off = 0;
      for (const b of list) { out.set(b, off); off += b.length; }
      return out;
    }
    static isBuffer(v) { return v instanceof PolyBuffer; }
    toString(encoding) {
      if (encoding === 'hex') return Array.from(this, (b) => b.toString(16).padStart(2, '0')).join('');
      if (encoding === 'base64') {
        let bin = '';
        for (let i = 0; i < this.length; i += 0x8000) {
          bin += String.fromCharCode.apply(null, this.subarray(i, i + 0x8000));
        }
        return btoa(bin);
      }
      return new TextDecoder().decode(this);
    }
  }
  globalThis.Buffer = PolyBuffer;
}

async function sha256Hex(bytes) {
  const digest = await crypto.subtle.digest('SHA-256', bytes);
  return Array.from(new Uint8Array(digest), (b) => b.toString(16).padStart(2, '0')).join('');
}

export function loadWeb3() {
  if (pending) return pending;
  pending = (async () => {
    if (globalThis.solanaWeb3) return globalThis.solanaWeb3;
    ensureBufferPolyfill();
    let buf;
    try {
      const res = await fetch(SCRIPT_URL, { cache: 'force-cache' });
      if (!res.ok) throw new Error(`HTTP ${res.status}`);
      buf = await res.arrayBuffer();
    } catch (err) {
      pending = null; // allow a retry after a transient network failure
      throw new Error(`Failed to load @solana/web3.js from ${SCRIPT_URL}: ${err?.message || err}`);
    }
    const digest = await sha256Hex(buf);
    if (digest !== SCRIPT_SHA256) {
      pending = null;
      throw new Error(`@solana/web3.js integrity check failed (sha256 ${digest})`);
    }
    return await new Promise((resolve, reject) => {
      const blobUrl = URL.createObjectURL(new Blob([buf], { type: 'text/javascript' }));
      const script = document.createElement('script');
      script.src = blobUrl;
      script.async = true;
      const cleanup = () => URL.revokeObjectURL(blobUrl);
      script.onload = () => {
        cleanup();
        if (globalThis.solanaWeb3) resolve(globalThis.solanaWeb3);
        else {
          script.remove();
          pending = null;
          reject(new Error(`@solana/web3.js loaded from ${SCRIPT_URL} but globalThis.solanaWeb3 is missing`));
        }
      };
      script.onerror = () => {
        cleanup();
        script.remove();
        pending = null; // allow a retry after a transient execution failure
        reject(new Error(`Failed to execute @solana/web3.js from ${SCRIPT_URL}`));
      };
      document.head.appendChild(script);
    });
  })();
  return pending;
}
