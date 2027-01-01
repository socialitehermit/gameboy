// Loads the pinned, same-origin @solana/web3.js 1.98.0 IIFE once and returns the `solanaWeb3` global.
const SCRIPT_URL = new URL('./vendor/solana-web3.js-1.98.0.iife.min.js', import.meta.url).href;
let pending = null;

export function loadWeb3() {
  if (pending) return pending;
  pending = new Promise((resolve, reject) => {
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
    script.onerror = () => reject(new Error(`Failed to load @solana/web3.js from ${SCRIPT_URL}`));
    document.head.appendChild(script);
  });
  return pending;
}
