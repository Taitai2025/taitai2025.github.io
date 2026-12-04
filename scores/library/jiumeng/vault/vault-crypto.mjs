import {
  FORMAT, CHUNK_SIZE, VaultFormatError, abortError, isRecord,
  loadEncryptedChunk, validateTransportDescriptor,
} from './chunk-transport.mjs?v=cebf722e4210';

export {FORMAT, CHUNK_SIZE, VaultFormatError};
export const PASSWORD_ITERATIONS = 600_000;
export const CATALOGUE_AAD = FORMAT + ':catalog';
const MAX_CATALOGUE_BYTES = 32 * 1024 * 1024;
const encoder = new TextEncoder();
const decoder = new TextDecoder('utf-8', {fatal: true});

export class VaultDecryptionError extends Error {
  constructor() {
    super('无法解锁总谱库，请检查访问密码或重新加载后再试。');
    this.name = 'VaultDecryptionError';
  }
}

export class VaultIntegrityError extends Error {
  constructor() {
    super('总谱分块校验未通过，请重新加载后再试。');
    this.name = 'VaultIntegrityError';
  }
}

export function decodeBase64Url(value, expectedLength) {
  if (typeof value !== 'string' || value.length === 0
      || value.length > Math.ceil(MAX_CATALOGUE_BYTES * 4 / 3)
      || !/^[A-Za-z0-9_-]+$/.test(value)) throw new VaultFormatError();
  let binary;
  try {
    binary = atob(value.replace(/-/g, '+').replace(/_/g, '/') + '='.repeat((4 - value.length % 4) % 4));
  } catch { throw new VaultFormatError(); }
  const canonical = btoa(binary).replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/g, '');
  if (canonical !== value || (expectedLength !== undefined && binary.length !== expectedLength)) throw new VaultFormatError();
  const bytes = new Uint8Array(binary.length);
  for (let i = 0; i < binary.length; i += 1) bytes[i] = binary.charCodeAt(i);
  return bytes;
}

function exactKeys(value, keys) {
  return isRecord(value) && Object.keys(value).length === keys.length && keys.every(key => Object.hasOwn(value, key));
}

export function validateFileDescriptor(value) {
  const transport = validateTransportDescriptor(value);
  if (typeof value.sha256 !== 'string' || !/^[0-9a-f]{64}$/.test(value.sha256)) throw new VaultFormatError();
  decodeBase64Url(value.key, 32).fill(0);
  decodeBase64Url(value.noncePrefix, 8).fill(0);
  return Object.freeze({...transport, key: value.key, noncePrefix: value.noncePrefix, sha256: value.sha256});
}

export function validateCatalogue(value) {
  if (!exactKeys(value, ['format', 'html', 'updatedAt', 'count', 'totalBytes', 'files'])
      || value.format !== FORMAT || typeof value.html !== 'string' || value.html.length < 1
      || value.html.length > MAX_CATALOGUE_BYTES
      || typeof value.updatedAt !== 'string' || !/^\d{4}-\d{2}-\d{2}T/.test(value.updatedAt)
      || !Number.isFinite(Date.parse(value.updatedAt))
      || !Number.isSafeInteger(value.count) || value.count < 1
      || !Number.isSafeInteger(value.totalBytes) || value.totalBytes < 1
      || !isRecord(value.files)) throw new VaultFormatError();
  // A full DOM allowlist is applied by the UI before insertion. These format
  // checks also prevent accidentally shipping a complete executable page.
  if (/<\s*\/?\s*(?:script|iframe|object|embed|base|meta|link|style|html|body)\b/i.test(value.html)
      || /chatgpt\.site/i.test(value.html)) throw new VaultFormatError();
  const entries = Object.entries(value.files);
  if (entries.length !== value.count) throw new VaultFormatError();
  const files = Object.create(null);
  const identities = new Set();
  let total = 0;
  for (const [bv, descriptor] of entries) {
    if (!/^BV[A-Za-z0-9]{10}$/.test(bv)) throw new VaultFormatError();
    const file = validateFileDescriptor(descriptor);
    if (identities.has(file.fileId)) throw new VaultFormatError();
    identities.add(file.fileId);
    total += file.bytes;
    if (!Number.isSafeInteger(total)) throw new VaultFormatError();
    files[bv] = file;
  }
  if (total !== value.totalBytes) throw new VaultFormatError();
  return Object.freeze({format: FORMAT, html: value.html, updatedAt: value.updatedAt,
    count: value.count, totalBytes: total, files: Object.freeze(files)});
}

export async function decryptCatalogue(password, envelope) {
  if (typeof password !== 'string' || password.length < 1 || password.length > 256) throw new VaultDecryptionError();
  if (!exactKeys(envelope, ['format', 'kdf', 'nonce', 'data']) || envelope.format !== FORMAT
      || !exactKeys(envelope.kdf, ['name', 'hash', 'iterations', 'salt'])
      || envelope.kdf.name !== 'PBKDF2' || envelope.kdf.hash !== 'SHA-256'
      || envelope.kdf.iterations !== PASSWORD_ITERATIONS) throw new VaultFormatError();
  const salt = decodeBase64Url(envelope.kdf.salt, 16);
  const nonce = decodeBase64Url(envelope.nonce, 12);
  const encrypted = decodeBase64Url(envelope.data);
  if (encrypted.length < 17 || encrypted.length > MAX_CATALOGUE_BYTES) throw new VaultFormatError();
  const input = encoder.encode(password);
  password = null;
  if (input.byteLength > 1024) { input.fill(0); throw new VaultDecryptionError(); }
  let raw;
  try {
    const baseKey = await crypto.subtle.importKey('raw', input, 'PBKDF2', false, ['deriveKey']);
    input.fill(0);
    const key = await crypto.subtle.deriveKey({name: 'PBKDF2', hash: 'SHA-256', iterations: PASSWORD_ITERATIONS, salt},
      baseKey, {name: 'AES-GCM', length: 256}, false, ['decrypt']);
    raw = new Uint8Array(await crypto.subtle.decrypt({name: 'AES-GCM', iv: nonce, tagLength: 128,
      additionalData: encoder.encode(CATALOGUE_AAD)}, key, encrypted));
  } catch {
    throw new VaultDecryptionError();
  } finally {
    input.fill(0);
    salt.fill(0);
    nonce.fill(0);
  }
  try {
    let catalogue;
    try { catalogue = JSON.parse(decoder.decode(raw)); }
    catch { throw new VaultFormatError(); }
    return validateCatalogue(catalogue);
  } finally { raw.fill(0); }
}

function checkIndex(descriptor, index) {
  if (!Number.isSafeInteger(index) || index < 0 || index >= descriptor.chunks.length || index > 0xffffffff) throw new VaultFormatError();
}

function makeAad(descriptor, index) {
  const length = Math.min(CHUNK_SIZE, descriptor.bytes - index * CHUNK_SIZE);
  return encoder.encode(`${FORMAT}|${descriptor.fileId}|${index}|${descriptor.bytes}|${length}`);
}

function makeIv(prefix, index) {
  const result = new Uint8Array(12);
  result.set(prefix);
  new DataView(result.buffer).setUint32(8, index, false);
  return result;
}

export function chunkAad(descriptor, index) {
  const safe = validateTransportDescriptor(descriptor);
  checkIndex(safe, index);
  return makeAad(safe, index);
}

export function chunkIv(descriptor, index) {
  const safe = validateTransportDescriptor(descriptor);
  checkIndex(safe, index);
  const prefix = decodeBase64Url(descriptor.noncePrefix, 8);
  try { return makeIv(prefix, index); }
  finally { prefix.fill(0); }
}

function abortable(promise, signal) {
  if (signal.aborted) return Promise.reject(abortError());
  return new Promise((resolve, reject) => {
    const onAbort = () => { cleanup(); reject(abortError()); };
    const cleanup = () => signal.removeEventListener('abort', onAbort);
    signal.addEventListener('abort', onAbort, {once: true});
    Promise.resolve(promise).then(value => { cleanup(); resolve(value); }, error => { cleanup(); reject(error); });
  });
}

// Synchronous factory: all work, including key import, starts on demand.
export function createVaultFileReader(descriptor, {signal, onProgress, loadChunk = loadEncryptedChunk} = {}) {
  let checked = validateFileDescriptor(descriptor);
  const transport = validateTransportDescriptor(checked);
  const sha256 = checked.sha256;
  let keyBytes = decodeBase64Url(checked.key, 32);
  let noncePrefix = decodeBase64Url(checked.noncePrefix, 8);
  checked = null;
  descriptor = null;
  if (typeof loadChunk !== 'function' || (onProgress !== undefined && typeof onProgress !== 'function')
      || (signal && (typeof signal.addEventListener !== 'function' || typeof signal.aborted !== 'boolean'))) throw new VaultFormatError();
  const controller = new AbortController();
  const cache = new Map();
  const pending = new Map();
  const queue = [];
  const counted = new Set();
  let loaded = 0;
  let active = 0;
  let disposed = false;
  let key = null;
  let keyPromise = null;

  function ensureOpen() {
    if (disposed || controller.signal.aborted) throw abortError();
  }

  function getKey() {
    ensureOpen();
    if (key) return Promise.resolve(key);
    if (!keyPromise) {
      const bytes = keyBytes;
      keyBytes = null;
      keyPromise = crypto.subtle.importKey('raw', bytes, {name: 'AES-GCM'}, false, ['decrypt']).then(imported => {
        ensureOpen();
        key = imported;
        return imported;
      }).finally(() => bytes.fill(0));
    }
    return keyPromise;
  }

  function remember(index, plaintext) {
    cache.delete(index);
    cache.set(index, plaintext);
    while (cache.size > 2) {
      // Drop the reference rather than overwriting: another concurrent range
      // may be about to copy that same authenticated buffer.
      cache.delete(cache.keys().next().value);
    }
  }

  async function decryptChunk(index) {
    ensureOpen();
    const ciphertext = await abortable(Promise.resolve().then(() => {
      ensureOpen();
      return loadChunk(transport, index, {signal: controller.signal});
    }), controller.signal);
    ensureOpen();
    if (!(ciphertext instanceof Uint8Array) || ciphertext.byteLength !== transport.chunks[index].cipherBytes) throw new VaultIntegrityError();
    const imported = await getKey();
    ensureOpen();
    let plaintext;
    try {
      plaintext = new Uint8Array(await crypto.subtle.decrypt({name: 'AES-GCM', tagLength: 128,
        iv: makeIv(noncePrefix, index), additionalData: makeAad(transport, index)}, imported, new Uint8Array(ciphertext)));
    } catch {
      ensureOpen();
      throw new VaultIntegrityError();
    }
    if (disposed) { plaintext.fill(0); throw abortError(); }
    if (plaintext.byteLength !== transport.chunks[index].cipherBytes - 16) { plaintext.fill(0); throw new VaultIntegrityError(); }
    remember(index, plaintext);
    if (!counted.has(index)) {
      counted.add(index);
      loaded += plaintext.byteLength;
      // Observer code cannot corrupt an otherwise valid read.
      try { onProgress?.({loaded, total: transport.bytes, chunkIndex: index}); } catch { /* no-op */ }
    }
    return plaintext;
  }

  function pump() {
    while (!disposed && active < 2 && queue.length) {
      const job = queue.shift();
      active += 1;
      decryptChunk(job.index).then(job.resolve, job.reject).finally(() => {
        active -= 1;
        pending.delete(job.index);
        pump();
      });
    }
  }

  function getChunk(index) {
    ensureOpen();
    if (cache.has(index)) {
      const value = cache.get(index);
      remember(index, value);
      return Promise.resolve(value);
    }
    if (pending.has(index)) return pending.get(index);
    let resolve, reject;
    const promise = new Promise((yes, no) => { resolve = yes; reject = no; });
    pending.set(index, promise);
    queue.push({index, resolve, reject});
    pump();
    return promise;
  }

  async function readRange(begin, endExclusive) {
    ensureOpen();
    if (!Number.isSafeInteger(begin) || !Number.isSafeInteger(endExclusive)
        || begin < 0 || endExclusive < begin || endExclusive > transport.bytes) throw new RangeError('总谱读取范围无效。');
    const result = new Uint8Array(endExclusive - begin);
    if (!result.length) return result;
    const first = Math.floor(begin / CHUNK_SIZE);
    const last = Math.floor((endExclusive - 1) / CHUNK_SIZE);
    try {
      for (let index = first; index <= last; index += 2) {
        const indices = index < last ? [index, index + 1] : [index];
        const chunks = await Promise.all(indices.map(getChunk));
        ensureOpen();
        for (let i = 0; i < indices.length; i += 1) {
          const offset = indices[i] * CHUNK_SIZE;
          const start = Math.max(begin, offset);
          const end = Math.min(endExclusive, offset + chunks[i].byteLength);
          result.set(chunks[i].subarray(start - offset, end - offset), start - begin);
        }
      }
      return result;
    } catch (error) { result.fill(0); throw error; }
  }

  async function* streamChunks() {
    ensureOpen();
    for (let index = 0; index < transport.chunks.length; index += 1) {
      const chunk = await getChunk(index);
      ensureOpen();
      yield new Uint8Array(chunk);
    }
  }

  function dispose() {
    if (disposed) return;
    disposed = true;
    controller.abort();
    signal?.removeEventListener('abort', dispose);
    for (const job of queue.splice(0)) job.reject(abortError());
    for (const chunk of cache.values()) chunk.fill(0);
    cache.clear();
    pending.clear();
    counted.clear();
    keyBytes?.fill(0);
    noncePrefix?.fill(0);
    keyBytes = null;
    noncePrefix = null;
    key = null;
    keyPromise = null;
  }

  signal?.addEventListener('abort', dispose, {once: true});
  if (signal?.aborted) dispose();
  return Object.freeze({bytes: transport.bytes, sha256, readRange, streamChunks, dispose});
}
