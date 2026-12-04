// Runs only inside a sandboxed, opaque-origin iframe. This file has no access
// to the parent's DOM or keys; its sole output is one validated ciphertext.
(() => {
  'use strict';
  const PARENT_ORIGIN = 'https://taitai2025.github.io';
  const MAX_CIPHER_BYTES = 8 * 1024 * 1024 + 16;
  const RELEASE_URL = /^https:\/\/github\.com\/Taitai2025\/taitai2025\.github\.io\/releases\/download\/jiumeng-vault-2026120[24]-0[1-4]\/([^/?#]+)$/;
  const ALPHABET = 'ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/';
  let request = null;
  let script = null;
  let timer;
  let finished = false;

  function finish(ciphertext) {
    if (finished || !request) return;
    finished = true;
    clearTimeout(timer);
    window.removeEventListener('message', receive);
    if (script) { script.onerror = null; script.onload = null; script.remove(); }
    if (ciphertext) {
      window.parent.postMessage({type: 'jiumeng-vault-chunk', requestId: request.requestId,
        fileId: request.fileId, index: request.index, cipherBytes: request.cipherBytes,
        ciphertext: ciphertext.buffer}, PARENT_ORIGIN, [ciphertext.buffer]);
    } else {
      window.parent.postMessage({type: 'jiumeng-vault-error', requestId: request.requestId}, PARENT_ORIGIN);
    }
  }

  function decodeCiphertext(base64, bytes) {
    if (typeof base64 !== 'string' || base64.length !== Math.ceil(bytes / 3) * 4
        || !/^[A-Za-z0-9+/]*={0,2}$/.test(base64)) throw new Error('Invalid ciphertext');
    const padding = (3 - bytes % 3) % 3;
    if (!base64.endsWith('='.repeat(padding)) || base64.indexOf('=') !== (padding ? base64.length - padding : -1)) throw new Error('Invalid padding');
    const last = ALPHABET.indexOf(base64[base64.length - padding - 1]);
    if ((padding === 2 && (last & 15)) || (padding === 1 && (last & 3))) throw new Error('Invalid padding bits');
    const binary = atob(base64);
    if (binary.length !== bytes) throw new Error('Invalid ciphertext length');
    const result = new Uint8Array(bytes);
    for (let i = 0; i < bytes; i += 1) result[i] = binary.charCodeAt(i);
    return result;
  }

  Object.defineProperty(window, '__jiumengChunk', {configurable: false, writable: false,
    value(fileId, index, base64) {
      if (!request || finished) return;
      if (fileId !== request.fileId || index !== request.index) { finish(null); return; }
      try { finish(decodeCiphertext(base64, request.cipherBytes)); }
      catch { finish(null); }
    },
  });

  function receive(event) {
    if (request || finished || window.parent === window || event.source !== window.parent || event.origin !== PARENT_ORIGIN) return;
    const value = event.data;
    if (!value || typeof value !== 'object' || Array.isArray(value) || value.type !== 'jiumeng-vault-load'
        || typeof value.requestId !== 'string' || !/^[0-9a-f]{32}$/.test(value.requestId)
        || typeof value.fileId !== 'string' || !/^[0-9a-f]{32}$/.test(value.fileId)
        || !Number.isSafeInteger(value.index) || value.index < 0 || value.index > 0xffffffff
        || !Number.isSafeInteger(value.cipherBytes) || value.cipherBytes < 17 || value.cipherBytes > MAX_CIPHER_BYTES
        || typeof value.url !== 'string') return;
    const match = RELEASE_URL.exec(value.url);
    if (!match || match[1] !== `${value.fileId}-${String(value.index).padStart(5, '0')}.js`) return;
    request = {requestId: value.requestId, fileId: value.fileId, index: value.index, cipherBytes: value.cipherBytes};
    script = document.createElement('script');
    script.async = true;
    script.referrerPolicy = 'no-referrer';
    script.src = value.url;
    script.onerror = () => finish(null);
    script.onload = () => { if (!finished) finish(null); };
    timer = setTimeout(() => finish(null), 90_000);
    document.head.appendChild(script);
  }
  window.addEventListener('message', receive);
})();
