// This module transports ciphertext only. Passwords, file keys, nonce prefixes,
// catalogue HTML and decrypted PDF bytes never enter the loader iframe.
export const FORMAT = 'jiumeng-vault-v1';
export const CHUNK_SIZE = 8 * 1024 * 1024;
export const VAULT_ORIGIN = 'https://taitai2025.github.io';
export const LOADER_URL = VAULT_ORIGIN + '/scores/library/jiumeng/vault/chunk-loader.html?v=9767e204264e';
export const TRANSPORT_TIMEOUT_MS = 90_000;
const MAX_ACTIVE = 2;
const RELEASE_URL = /^https:\/\/github\.com\/Taitai2025\/taitai2025\.github\.io\/releases\/download\/jiumeng-vault-2026120[24]-0[1-4]\/([^/?#]+)$/;
let active = 0;
const waiting = [];

export class VaultFormatError extends Error {
  constructor(message = '总谱库数据格式无效。') {
    super(message);
    this.name = 'VaultFormatError';
  }
}

export class VaultTransportError extends Error {
  constructor(code = 'LOAD_FAILED') {
    super(code === 'TIMEOUT' ? '分块读取超时，请重试。' : '暂时无法读取总谱分块，请重试。');
    this.name = 'VaultTransportError';
    this.code = code;
  }
}

export function abortError() {
  return new DOMException('读取已取消。', 'AbortError');
}

export function isRecord(value) {
  return value !== null && typeof value === 'object' && !Array.isArray(value)
    && (Object.getPrototypeOf(value) === Object.prototype || Object.getPrototypeOf(value) === null);
}

export function validateChunkUrl(url, fileId, index) {
  if (typeof url !== 'string') throw new VaultFormatError();
  const match = RELEASE_URL.exec(url);
  if (!match || match[1] !== `${fileId}-${String(index).padStart(5, '0')}.js`) throw new VaultFormatError();
  return url;
}

// Return a fresh, immutable, deliberately key-free snapshot. Callers may safely
// hand this descriptor to an alternative transport without disclosing the DEK.
export function validateTransportDescriptor(value) {
  if (!isRecord(value) || typeof value.fileId !== 'string' || !/^[0-9a-f]{32}$/.test(value.fileId)
      || !Number.isSafeInteger(value.bytes) || value.bytes < 1
      || value.chunkSize !== CHUNK_SIZE || !Array.isArray(value.chunks)) throw new VaultFormatError();
  const count = Math.ceil(value.bytes / CHUNK_SIZE);
  if (count > 0x100000000 || value.chunks.length !== count) throw new VaultFormatError();
  const chunks = value.chunks.map((chunk, index) => {
    const length = Math.min(CHUNK_SIZE, value.bytes - index * CHUNK_SIZE);
    if (!isRecord(chunk) || chunk.index !== index || chunk.cipherBytes !== length + 16) throw new VaultFormatError();
    return Object.freeze({index, cipherBytes: chunk.cipherBytes, url: validateChunkUrl(chunk.url, value.fileId, index)});
  });
  return Object.freeze({fileId: value.fileId, bytes: value.bytes, chunkSize: CHUNK_SIZE, chunks: Object.freeze(chunks)});
}

function randomRequestId() {
  return Array.from(crypto.getRandomValues(new Uint8Array(16)), byte => byte.toString(16).padStart(2, '0')).join('');
}

function frameRequest(descriptor, index, signal) {
  return new Promise((resolve, reject) => {
    if (signal?.aborted) { reject(abortError()); return; }
    if (typeof window === 'undefined' || typeof document === 'undefined') {
      reject(new VaultTransportError('NO_BROWSER'));
      return;
    }
    const frame = document.createElement('iframe');
    frame.setAttribute('sandbox', 'allow-scripts');
    frame.setAttribute('aria-hidden', 'true');
    frame.setAttribute('tabindex', '-1');
    frame.hidden = true;
    frame.referrerPolicy = 'no-referrer';
    frame.src = LOADER_URL;
    const requestId = randomRequestId();
    const chunk = descriptor.chunks[index];
    let expectedSource = null;
    let sent = false;
    let settled = false;
    let timeout;

    const cleanup = () => {
      clearTimeout(timeout);
      window.removeEventListener('message', onMessage);
      signal?.removeEventListener('abort', onAbort);
      frame.onload = null;
      frame.onerror = null;
      frame.remove();
      expectedSource = null;
    };
    const finish = (error, value) => {
      if (settled) return;
      settled = true;
      cleanup();
      if (error) reject(error); else resolve(value);
    };
    const onAbort = () => finish(abortError());
    const onMessage = event => {
      // A sandbox without allow-same-origin must report the opaque origin null.
      if (!expectedSource || event.source !== expectedSource || event.origin !== 'null') return;
      const message = event.data;
      if (!isRecord(message) || message.requestId !== requestId) return;
      if (message.type === 'jiumeng-vault-error') { finish(new VaultTransportError('LOADER_FAILED')); return; }
      if (message.type !== 'jiumeng-vault-chunk') return;
      if (message.fileId !== descriptor.fileId || message.index !== index
          || message.cipherBytes !== chunk.cipherBytes || !(message.ciphertext instanceof ArrayBuffer)
          || message.ciphertext.byteLength !== chunk.cipherBytes) {
        finish(new VaultTransportError('INVALID_CHUNK'));
        return;
      }
      finish(null, new Uint8Array(message.ciphertext));
    };

    window.addEventListener('message', onMessage);
    signal?.addEventListener('abort', onAbort, {once: true});
    frame.onerror = () => finish(new VaultTransportError('FRAME_FAILED'));
    frame.onload = () => {
      if (sent || settled) return;
      expectedSource = frame.contentWindow;
      if (!expectedSource) { finish(new VaultTransportError('FRAME_FAILED')); return; }
      sent = true;
      // The target has an opaque origin, so '*' is necessary. The receiver
      // independently checks its parent window and the exact HTTPS origin.
      expectedSource.postMessage({
        type: 'jiumeng-vault-load', requestId,
        fileId: descriptor.fileId, index, url: chunk.url, cipherBytes: chunk.cipherBytes,
      }, '*');
    };
    timeout = setTimeout(() => finish(new VaultTransportError('TIMEOUT')), TRANSPORT_TIMEOUT_MS);
    try { (document.body || document.documentElement).appendChild(frame); }
    catch { finish(new VaultTransportError('FRAME_FAILED')); }
  });
}

function pump() {
  while (active < MAX_ACTIVE && waiting.length) {
    const job = waiting.shift();
    job.signal?.removeEventListener('abort', job.cancelQueued);
    if (job.signal?.aborted) { job.reject(abortError()); continue; }
    active += 1;
    frameRequest(job.descriptor, job.index, job.signal).then(job.resolve, job.reject).finally(() => {
      active -= 1;
      pump();
    });
  }
}

export async function loadEncryptedChunk(descriptor, index, {signal} = {}) {
  const safe = validateTransportDescriptor(descriptor);
  if (!Number.isSafeInteger(index) || index < 0 || index >= safe.chunks.length) throw new VaultFormatError();
  if (signal && (typeof signal.addEventListener !== 'function' || typeof signal.aborted !== 'boolean')) throw new VaultFormatError();
  if (signal?.aborted) throw abortError();
  return new Promise((resolve, reject) => {
    const job = {descriptor: safe, index, signal, resolve, reject};
    job.cancelQueued = () => {
      const position = waiting.indexOf(job);
      if (position < 0) return;
      waiting.splice(position, 1);
      signal.removeEventListener('abort', job.cancelQueued);
      reject(abortError());
    };
    waiting.push(job);
    signal?.addEventListener('abort', job.cancelQueued, {once: true});
    pump();
  });
}
