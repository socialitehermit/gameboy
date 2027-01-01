// Loads the pinned, same-origin @solana/web3.js 1.98.0 IIFE once and returns the `solanaWeb3` global.
const SCRIPT_URL = new URL('./vendor/solana-web3.js-1.98.0.iife.min.js', import.meta.url).href;
let pending = null;

// The browser IIFE's bigint layout helper references a global `Buffer` (Buffer.from(hex, 'hex'))
// that the bundle's internal polyfill doesn't export. Provide a tiny compatible global first.
function ensureBufferPolyfill() {
  if (globalThis.Buffer) return;
  class PolyBuffer extends Uint8Array {
    static from(value, encoding) {
      if (typeof value === 'string') {
        if (encoding === 'hex') {
          const clean = value.length % 2 ? `0${value}` : value;
          const out = new PolyBuffer(clean.length / 2);
          for (let i = 0; i < out.length; i++) out[i] = parseInt(clean.slice(i * 2, i * 2 + 2), 16);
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
      if (value instanceof ArrayBuffer) return new PolyBuffer(value);
      if (ArrayBuffer.isView(value)) return new PolyBuffer(value.buffer, value.byteOffset, value.byteLength);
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
      if (encoding === 'base64') return btoa(String.fromCharCode(...this));
      return new TextDecoder().decode(this);
    }
  }
  globalThis.Buffer = PolyBuffer;
}

export function loadWeb3() {
  if (pending) return pending;
  pending = new Promise((resolve, reject) => {
    ensureBufferPolyfill();
    if (globalThis.solanaWeb3) {
      resolve(globalThis.solanaWeb3);
      return;
    }
    const script = document.createElement('script');
    script.src = SCRIPT_URL;
    script.async = true;
    script.onload = () => {
      if (globalThis.solanaWeb3) resolve(globalThis.solanaWeb3);
      else reject(new Error(`@solana/web3.js loaded from ${SCRIPT_URL} but globalThis.solanaWeb3 is missing`));
    };
    script.onerror = () => {
      script.remove();
      pending = null; // allow a retry after a transient network failure
      reject(new Error(`Failed to load @solana/web3.js from ${SCRIPT_URL}`));
    };
    script.onload = ((prev) => () => {
      if (!globalThis.solanaWeb3) {
        script.remove();
        pending = null;
        reject(new Error(`@solana/web3.js loaded from ${SCRIPT_URL} but globalThis.solanaWeb3 is missing`));
        return;
      }
      prev();
    })(script.onload);
    document.head.appendChild(script);
  });
  return pending;
}
