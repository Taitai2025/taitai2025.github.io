import assert from 'node:assert/strict';
import {before, test} from 'node:test';
import {createCipheriv, createHash, pbkdf2Sync, randomBytes} from 'node:crypto';
import {readFile} from 'node:fs/promises';
import vm from 'node:vm';
import {setImmediate as immediate} from 'node:timers/promises';
import {
  decryptCatalogue, createVaultFileReader, validateCatalogue, validateFileDescriptor,
  decodeBase64Url, chunkAad, chunkIv, CHUNK_SIZE, PASSWORD_ITERATIONS,
} from '../../scores/library/jiumeng/vault/vault-crypto.mjs';
import {
  loadEncryptedChunk, validateChunkUrl, validateTransportDescriptor,
  LOADER_URL, VAULT_ORIGIN, TRANSPORT_TIMEOUT_MS,
} from '../../scores/library/jiumeng/vault/chunk-transport.mjs';

// Every credential and byte below is synthetic and public test material.
const FORMAT = 'jiumeng-vault-v1';
const TEST_PASSWORD = 'public-test-password-only-总谱';
const SALT = Buffer.from('00112233445566778899aabbccddeeff', 'hex');
const FILE_KEY = Buffer.from('09'.repeat(32), 'hex');
const PREFIX = Buffer.from('1020304050607080', 'hex');
const RELEASE_ROOT = 'https://github.com/Taitai2025/taitai2025.github.io/releases/download/jiumeng-vault-20261202-01/';
const clone = value => structuredClone(value);
let small, large, catalogue, envelope, catalogueKey, loaderSource;

function fixture(bytes, fileId) {
  const plaintext = new Uint8Array(bytes);
  for (let i = 0; i < bytes; i += 1) plaintext[i] = (i * 17 + 23) & 255;
  const descriptor = {fileId, key: FILE_KEY.toString('base64url'), noncePrefix: PREFIX.toString('base64url'),
    bytes, sha256: createHash('sha256').update(plaintext).digest('hex'), chunkSize: CHUNK_SIZE, chunks: []};
  const ciphertext = [];
  for (let index = 0; index * CHUNK_SIZE < bytes; index += 1) {
    const body = plaintext.subarray(index * CHUNK_SIZE, Math.min(bytes, (index + 1) * CHUNK_SIZE));
    const iv = Buffer.alloc(12);
    PREFIX.copy(iv);
    iv.writeUInt32BE(index, 8);
    const cipher = createCipheriv('aes-256-gcm', FILE_KEY, iv);
    cipher.setAAD(Buffer.from(`${FORMAT}|${fileId}|${index}|${bytes}|${body.length}`));
    ciphertext.push(new Uint8Array(Buffer.concat([cipher.update(body), cipher.final(), cipher.getAuthTag()])));
    descriptor.chunks.push({index, url: RELEASE_ROOT + fileId + '-' + String(index).padStart(5, '0') + '.js', cipherBytes: body.length + 16});
  }
  return {descriptor, plaintext, ciphertext};
}

function sealCatalogue(value, aad = FORMAT + ':catalog') {
  const nonce = randomBytes(12);
  const cipher = createCipheriv('aes-256-gcm', catalogueKey, nonce);
  cipher.setAAD(Buffer.from(aad));
  const body = Buffer.from(typeof value === 'string' ? value : JSON.stringify(value));
  const data = Buffer.concat([cipher.update(body), cipher.final(), cipher.getAuthTag()]);
  return {format: FORMAT, kdf: {name: 'PBKDF2', hash: 'SHA-256', iterations: 600000, salt: SALT.toString('base64url')},
    nonce: nonce.toString('base64url'), data: data.toString('base64url')};
}

before(async () => {
  small = fixture(97, '0123456789abcdef0123456789abcdef');
  large = fixture(CHUNK_SIZE * 2 + 37, 'fedcba9876543210fedcba9876543210');
  catalogue = {format: FORMAT, html: '<main><h1>合成测试目录</h1></main>', updatedAt: '2026-12-02T00:00:00Z',
    count: 1, totalBytes: small.descriptor.bytes, files: {BV1234567890: small.descriptor}};
  catalogueKey = pbkdf2Sync(TEST_PASSWORD, SALT, 600000, 32, 'sha256');
  envelope = sealCatalogue(catalogue);
  loaderSource = await readFile(new URL('../../scores/library/jiumeng/vault/chunk-loader.js', import.meta.url), 'utf8');
});

test('catalogue decrypts the independent Node PBKDF2/AES-GCM fixture and returns immutable validated metadata', async () => {
  assert.equal(PASSWORD_ITERATIONS, 600000);
  const result = await decryptCatalogue(TEST_PASSWORD, envelope);
  assert.equal(result.html, catalogue.html);
  assert.equal(result.count, 1);
  assert.deepEqual(JSON.parse(JSON.stringify(result.files)), catalogue.files);
  assert.ok(Object.isFrozen(result));
  assert.ok(Object.isFrozen(result.files.BV1234567890.chunks));
});

test('wrong passwords, changed ciphertext, nonce and catalogue/checkpoint domain separation fail closed', async () => {
  await assert.rejects(decryptCatalogue('wrong-public-test-password', envelope), {name: 'VaultDecryptionError'});
  const damaged = clone(envelope);
  const bytes = Buffer.from(damaged.data, 'base64url');
  bytes[bytes.length - 1] ^= 1;
  damaged.data = bytes.toString('base64url');
  await assert.rejects(decryptCatalogue(TEST_PASSWORD, damaged), {name: 'VaultDecryptionError'});
  const nonceChanged = {...envelope, nonce: randomBytes(12).toString('base64url')};
  await assert.rejects(decryptCatalogue(TEST_PASSWORD, nonceChanged), {name: 'VaultDecryptionError'});
  await assert.rejects(decryptCatalogue(TEST_PASSWORD, sealCatalogue(catalogue, FORMAT + ':checkpoint')), {name: 'VaultDecryptionError'});
});

test('malformed envelope and KDF inputs are rejected before decryption', async () => {
  const candidates = [null, [], {...envelope, format: 'other'}, {...envelope, nonce: 'AA'}, {...envelope, data: 'AA'},
    {...envelope, extra: true}, {...envelope, kdf: {...envelope.kdf, iterations: 100000}},
    {...envelope, kdf: {...envelope.kdf, iterations: '600000'}}, {...envelope, kdf: {...envelope.kdf, hash: 'SHA-1'}},
    {...envelope, kdf: {...envelope.kdf, salt: SALT.toString('base64')}}, {...envelope, data: envelope.data + '='}];
  for (const value of candidates) await assert.rejects(decryptCatalogue(TEST_PASSWORD, value), {name: 'VaultFormatError'});
  for (const password of ['', null, 'a'.repeat(257)]) await assert.rejects(decryptCatalogue(password, envelope), {name: 'VaultDecryptionError'});
});

test('authenticated but invalid catalogue data never becomes a usable catalogue', async () => {
  await assert.rejects(decryptCatalogue(TEST_PASSWORD, sealCatalogue('not JSON')), {name: 'VaultFormatError'});
  for (const value of [
    {...catalogue, count: 2}, {...catalogue, totalBytes: 1}, {...catalogue, updatedAt: 'not-a-date'},
    {...catalogue, html: '<script>bad()</script>'}, {...catalogue, html: '<iframe src="/x"></iframe>'},
    {...catalogue, html: '<a href="https://example.chatgpt.site">old</a>'},
    {...catalogue, files: {constructor: small.descriptor}},
    {...catalogue, count: 2, totalBytes: 194, files: {BV1234567890: small.descriptor, BV0987654321: small.descriptor}},
  ]) assert.throws(() => validateCatalogue(value), {name: 'VaultFormatError'});
});

test('file descriptors reject unknown origins, old releases, path tricks, wrong block layout and malformed secrets', () => {
  const mutations = [
    d => { d.fileId = 'ABC'; }, d => { d.fileId = new String(d.fileId); }, d => { d.bytes = 0; }, d => { d.bytes = Number.MAX_SAFE_INTEGER + 1; },
    d => { d.chunkSize = 1024; }, d => { d.key = 'AA'; }, d => { d.noncePrefix += '='; }, d => { d.sha256 = 'f'.repeat(63); },
    d => { d.chunks[0].index = 1; }, d => { d.chunks[0].cipherBytes -= 1; }, d => { d.chunks.push(d.chunks[0]); },
    d => { d.chunks[0].url = d.chunks[0].url.replace('github.com', 'github.com.evil.example'); },
    d => { d.chunks[0].url += '?download=1'; }, d => { d.chunks[0].url += '#fragment'; },
    d => { d.chunks[0].url = d.chunks[0].url.replace('-01/', '-05/'); },
    d => { d.chunks[0].url = d.chunks[0].url.replace('https:', 'http:'); },
    d => { d.chunks[0].url = d.chunks[0].url.replace('-00000.js', '-0.js'); },
    d => { d.chunks[0].url = d.chunks[0].url.replace('github.com/', 'github.com:443/'); },
    d => { d.chunks[0].url = d.chunks[0].url.replace('Taitai2025/', 'elsewhere/'); },
  ];
  for (const mutate of mutations) { const d = clone(small.descriptor); mutate(d); assert.throws(() => validateFileDescriptor(d), {name: 'VaultFormatError'}); }
  assert.throws(() => decodeBase64Url('AB', 1), {name: 'VaultFormatError'});
  assert.throws(() => validateChunkUrl('javascript:alert(1)', small.descriptor.fileId, 0), {name: 'VaultFormatError'});
});

test('AAD decimal serialization and 96-bit nonce use the exact published protocol', () => {
  assert.equal(new TextDecoder().decode(chunkAad(large.descriptor, 2)), `${FORMAT}|${large.descriptor.fileId}|2|${large.descriptor.bytes}|37`);
  assert.equal(Buffer.from(chunkIv(large.descriptor, 2)).toString('hex'), '102030405060708000000002');
  assert.throws(() => chunkIv(large.descriptor, 0x100000000), {name: 'VaultFormatError'});
  assert.throws(() => chunkAad(large.descriptor, -1), {name: 'VaultFormatError'});
});

test('reader factory is synchronous; cross-block ranges match original bytes and caller mutations cannot alter the cache', async () => {
  const seen = [];
  const reader = createVaultFileReader(large.descriptor, {loadChunk: async (descriptor, index) => {
    seen.push(index);
    assert.equal('key' in descriptor, false);
    assert.equal('noncePrefix' in descriptor, false);
    assert.ok(Object.isFrozen(descriptor));
    return large.ciphertext[index];
  }});
  assert.equal(typeof reader.then, 'undefined');
  const begin = CHUNK_SIZE - 19, end = CHUNK_SIZE + 23;
  const bytes = await reader.readRange(begin, end);
  assert.deepEqual(bytes, large.plaintext.slice(begin, end));
  bytes.fill(0);
  assert.deepEqual(await reader.readRange(begin, end), large.plaintext.slice(begin, end));
  assert.deepEqual(seen, [0, 1]);
  assert.equal((await reader.readRange(large.descriptor.bytes, large.descriptor.bytes)).length, 0);
  reader.dispose();
});

test('overlapping requests merge and reader work never exceeds two active chunk loads', async () => {
  let active = 0, maximum = 0;
  const counts = new Map();
  const reader = createVaultFileReader(large.descriptor, {loadChunk: async (_, index) => {
    active += 1; maximum = Math.max(maximum, active); counts.set(index, (counts.get(index) || 0) + 1);
    await immediate(); active -= 1; return large.ciphertext[index];
  }});
  const values = await Promise.all([reader.readRange(0, 30), reader.readRange(15, 40),
    reader.readRange(CHUNK_SIZE, CHUNK_SIZE + 1), reader.readRange(CHUNK_SIZE * 2, CHUNK_SIZE * 2 + 1)]);
  assert.deepEqual(values[0], large.plaintext.slice(0, 30));
  assert.deepEqual(values[1], large.plaintext.slice(15, 40));
  assert.equal(maximum, 2);
  assert.deepEqual([...counts.entries()].sort(), [[0, 1], [1, 1], [2, 1]]);
  reader.dispose();
});

test('decrypted LRU cache retains at most two chunks and progress counts distinct chunks only', async () => {
  const calls = [], progress = [];
  const reader = createVaultFileReader(large.descriptor, {onProgress: value => progress.push(value),
    loadChunk: async (_, index) => { calls.push(index); return large.ciphertext[index]; }});
  for (const index of [0, 1, 2, 1, 0]) await reader.readRange(index * CHUNK_SIZE, index * CHUNK_SIZE + 1);
  assert.deepEqual(calls, [0, 1, 2, 0]);
  assert.equal(progress.length, 3);
  assert.deepEqual(progress.at(-1), {loaded: large.descriptor.bytes, total: large.descriptor.bytes, chunkIndex: 2});
  reader.dispose();
});

test('streamChunks emits copied original-PDF bytes in order', async () => {
  const reader = createVaultFileReader(small.descriptor, {loadChunk: async () => small.ciphertext[0]});
  const results = [];
  for await (const bytes of reader.streamChunks()) results.push(bytes);
  assert.equal(results.length, 1);
  assert.deepEqual(results[0], small.plaintext);
  results[0].fill(0);
  assert.deepEqual(await reader.readRange(0, 97), small.plaintext);
  reader.dispose();
});

test('tampered, swapped or metadata-rebound ciphertext is rejected before returning any PDF bytes', async () => {
  const altered = small.ciphertext[0].slice(); altered[0] ^= 1;
  for (const ciphertext of [altered, small.ciphertext[0].subarray(1), new ArrayBuffer(113)]) {
    const reader = createVaultFileReader(small.descriptor, {loadChunk: async () => ciphertext});
    await assert.rejects(reader.readRange(0, 1), {name: 'VaultIntegrityError'});
    reader.dispose();
  }
  const swapped = createVaultFileReader(large.descriptor, {loadChunk: async (_, index) => large.ciphertext[index === 0 ? 1 : 0]});
  await assert.rejects(swapped.readRange(0, 1), {name: 'VaultIntegrityError'}); swapped.dispose();
  const rebound = clone(large.descriptor);
  rebound.bytes += 1; rebound.chunks[2].cipherBytes += 1;
  const wrongLength = createVaultFileReader(rebound, {loadChunk: async () => large.ciphertext[0]});
  await assert.rejects(wrongLength.readRange(0, 1), {name: 'VaultIntegrityError'}); wrongLength.dispose();
});

test('a failed transport may be retried without retaining a failed pending promise', async () => {
  let calls = 0;
  const reader = createVaultFileReader(small.descriptor, {loadChunk: async () => {
    calls += 1; if (calls === 1) throw new Error('synthetic network failure'); return small.ciphertext[0];
  }});
  await assert.rejects(reader.readRange(0, 1), /synthetic/);
  assert.deepEqual(await reader.readRange(0, 1), small.plaintext.slice(0, 1));
  assert.equal(calls, 2);
  reader.dispose();
});

test('invalid ranges are rejected without invoking the transport', async () => {
  let calls = 0;
  const reader = createVaultFileReader(small.descriptor, {loadChunk: () => { calls += 1; }});
  for (const [begin, end] of [[-1, 1], [2, 1], [0, 98], [0.5, 1], [0, Infinity], ['0', 1]]) {
    await assert.rejects(reader.readRange(begin, end), {name: 'RangeError'});
  }
  assert.equal(calls, 0);
  reader.dispose();
});

test('dispose aborts active and queued work immediately even if the custom loader ignores cancellation', async () => {
  const signals = [];
  const reader = createVaultFileReader(large.descriptor, {loadChunk: (_, index, options) => {
    signals.push(options.signal); return new Promise(() => {});
  }});
  const reads = [reader.readRange(0, 1), reader.readRange(CHUNK_SIZE, CHUNK_SIZE + 1), reader.readRange(CHUNK_SIZE * 2, CHUNK_SIZE * 2 + 1)];
  const rejected = reads.map(promise => assert.rejects(promise, {name: 'AbortError'}));
  await immediate();
  assert.equal(signals.length, 2);
  reader.dispose(); reader.dispose();
  await Promise.all(rejected);
  assert.ok(signals.every(signal => signal.aborted));
  await assert.rejects(reader.readRange(0, 1), {name: 'AbortError'});
  await assert.rejects(reader.streamChunks().next(), {name: 'AbortError'});
});

test('external abort and already-aborted signals invalidate readers without leaking plaintext', async () => {
  const controller = new AbortController();
  const reader = createVaultFileReader(small.descriptor, {signal: controller.signal, loadChunk: async () => small.ciphertext[0]});
  assert.deepEqual(await reader.readRange(0, 1), small.plaintext.slice(0, 1));
  controller.abort();
  await assert.rejects(reader.readRange(0, 1), {name: 'AbortError'});
  let calls = 0;
  const already = createVaultFileReader(small.descriptor, {signal: controller.signal, loadChunk: async () => { calls += 1; }});
  await assert.rejects(already.readRange(0, 1), {name: 'AbortError'});
  assert.equal(calls, 0);
});

function fakeBrowser() {
  const previous = {window: globalThis.window, document: globalThis.document, setTimeout: globalThis.setTimeout, clearTimeout: globalThis.clearTimeout};
  const listeners = new Set(), timers = new Map(), frames = [];
  let serial = 0, maximum = 0;
  const window = {addEventListener(type, callback) { if (type === 'message') listeners.add(callback); },
    removeEventListener(type, callback) { listeners.delete(callback); }};
  const parentNode = {appendChild(frame) {
    frame.connected = true; frames.push(frame);
    maximum = Math.max(maximum, frames.filter(value => value.connected).length);
    queueMicrotask(() => frame.onload?.());
  }};
  const document = {body: parentNode, documentElement: parentNode, createElement(tag) {
    assert.equal(tag, 'iframe');
    const frame = {attributes: {}, messages: [], connected: false,
      setAttribute(key, value) { this.attributes[key] = value; },
      remove() { this.connected = false; },
    };
    frame.contentWindow = {postMessage(message, target) { frame.messages.push({message, target}); }};
    return frame;
  }};
  globalThis.window = window; globalThis.document = document;
  globalThis.setTimeout = (callback, milliseconds) => { const id = ++serial; timers.set(id, {callback, milliseconds}); return id; };
  globalThis.clearTimeout = id => timers.delete(id);
  return {frames, timers, listeners, get maximum() { return maximum; },
    dispatch(event) { for (const callback of [...listeners]) callback(event); },
    reply(frame, overrides = {}) {
      const request = frame.messages[0].message;
      const data = {type: 'jiumeng-vault-chunk', requestId: request.requestId, fileId: request.fileId,
        index: request.index, cipherBytes: request.cipherBytes, ciphertext: small.ciphertext[0].slice().buffer, ...overrides};
      this.dispatch({source: frame.contentWindow, origin: 'null', data});
    },
    restore() { Object.assign(globalThis, previous); },
  };
}

test('transport globally limits opaque HTTPS loader frames to two and sends only key-free ciphertext metadata', async () => {
  const browser = fakeBrowser();
  try {
    const requests = [0, 1, 2].map(() => loadEncryptedChunk(small.descriptor, 0));
    await immediate();
    assert.equal(browser.frames.length, 2);
    for (const frame of browser.frames) {
      assert.equal(frame.src, LOADER_URL);
      assert.equal(frame.srcdoc, undefined);
      assert.equal(frame.attributes.sandbox, 'allow-scripts');
      assert.equal(frame.messages[0].target, '*');
      assert.deepEqual(Object.keys(frame.messages[0].message).sort(), ['cipherBytes', 'fileId', 'index', 'requestId', 'type', 'url']);
      assert.equal(JSON.stringify(frame.messages).includes(small.descriptor.key), false);
    }
    assert.notEqual(browser.frames[0].messages[0].message.requestId, browser.frames[1].messages[0].message.requestId);
    browser.reply(browser.frames[0]);
    await immediate();
    assert.equal(browser.frames.length, 3);
    browser.reply(browser.frames[1]); browser.reply(browser.frames[2]);
    for (const value of await Promise.all(requests)) assert.deepEqual(value, small.ciphertext[0]);
    await immediate();
    assert.equal(browser.maximum, 2);
    assert.equal(browser.listeners.size, 0); assert.equal(browser.timers.size, 0);
    assert.ok(browser.frames.every(frame => !frame.connected));
  } finally { browser.restore(); }
});

test('spoofed frame/source/origin/correlation messages are ignored; matching malformed ciphertext is rejected', async () => {
  const browser = fakeBrowser();
  try {
    let settled = false;
    const request = loadEncryptedChunk(small.descriptor, 0).finally(() => { settled = true; });
    const rejection = assert.rejects(request, error => error.name === 'VaultTransportError' && error.code === 'INVALID_CHUNK');
    await immediate();
    const frame = browser.frames[0], data = frame.messages[0].message;
    browser.dispatch({source: {}, origin: 'null', data: {...data, type: 'jiumeng-vault-chunk'}});
    browser.dispatch({source: frame.contentWindow, origin: VAULT_ORIGIN, data: {...data, type: 'jiumeng-vault-chunk'}});
    browser.reply(frame, {requestId: 'f'.repeat(32)});
    await immediate(); assert.equal(settled, false);
    browser.reply(frame, {ciphertext: new ArrayBuffer(1)});
    await rejection;
    assert.equal(frame.connected, false);
  } finally { browser.restore(); }
});

test('transport timeout tears down the loader and active cancellation frees the queue', async () => {
  const browser = fakeBrowser();
  try {
    const request = loadEncryptedChunk(small.descriptor, 0);
    const rejection = assert.rejects(request, error => error.name === 'VaultTransportError' && error.code === 'TIMEOUT');
    await immediate();
    const timer = [...browser.timers.values()][0];
    assert.equal(timer.milliseconds, TRANSPORT_TIMEOUT_MS); timer.callback();
    await rejection; await immediate();
    assert.equal(browser.frames[0].connected, false);
    const controllers = [new AbortController(), new AbortController(), new AbortController()];
    const requests = controllers.map(controller => loadEncryptedChunk(small.descriptor, 0, {signal: controller.signal}));
    const failures = requests.map(promise => assert.rejects(promise, {name: 'AbortError'}));
    await immediate();
    assert.equal(browser.frames.length, 3);
    controllers[2].abort(); // queued job must never create an iframe
    controllers[0].abort(); controllers[1].abort();
    await Promise.all(failures); await immediate();
    assert.equal(browser.frames.length, 3);
    assert.equal(browser.timers.size, 0); assert.equal(browser.listeners.size, 0);
  } finally { browser.restore(); }
});

test('invalid transport metadata and already-aborted work create no iframe', async () => {
  const browser = fakeBrowser();
  try {
    const invalid = clone(small.descriptor); invalid.chunks[0].url = 'https://evil.example/payload.js';
    await assert.rejects(loadEncryptedChunk(invalid, 0), {name: 'VaultFormatError'});
    await assert.rejects(loadEncryptedChunk(small.descriptor, 1), {name: 'VaultFormatError'});
    const controller = new AbortController(); controller.abort();
    await assert.rejects(loadEncryptedChunk(small.descriptor, 0, {signal: controller.signal}), {name: 'AbortError'});
    assert.equal(browser.frames.length, 0);
    const safe = validateTransportDescriptor(small.descriptor);
    assert.equal('key' in safe, false); assert.equal('noncePrefix' in safe, false);
  } finally { browser.restore(); }
});

function loaderHarness() {
  const listeners = new Set(), scripts = [], messages = [], timers = new Set();
  const parent = {postMessage(...args) { messages.push(args); }};
  const window = {parent, addEventListener(type, fn) { listeners.add(fn); }, removeEventListener(type, fn) { listeners.delete(fn); }};
  const document = {head: {appendChild(script) { scripts.push(script); }}, createElement(tag) {
    assert.equal(tag, 'script'); return {remove() { this.removed = true; }};
  }};
  vm.runInNewContext(loaderSource, {window, document, Uint8Array, ArrayBuffer, atob,
    setTimeout(fn) { timers.add(fn); return fn; }, clearTimeout(fn) { timers.delete(fn); }});
  const packet = {type: 'jiumeng-vault-load', requestId: 'a'.repeat(32), fileId: small.descriptor.fileId,
    index: 0, url: small.descriptor.chunks[0].url, cipherBytes: small.ciphertext[0].length};
  return {window, parent, scripts, messages, timers, packet,
    send(value = packet, source = parent, origin = VAULT_ORIGIN) { for (const listener of [...listeners]) listener({source, origin, data: value}); },
  };
}

test('loader validates its parent and exact Release URL before creating a classic script', () => {
  const harness = loaderHarness();
  harness.send(harness.packet, {}, VAULT_ORIGIN);
  harness.send(harness.packet, harness.parent, 'https://other.example');
  harness.send({...harness.packet, url: 'https://evil.example/script.js'});
  harness.send({...harness.packet, url: harness.packet.url + '?x=1'});
  harness.send({...harness.packet, cipherBytes: CHUNK_SIZE + 17});
  assert.equal(harness.scripts.length, 0);
  harness.send(); harness.send();
  assert.equal(harness.scripts.length, 1);
  const script = harness.scripts[0];
  assert.equal(script.src, harness.packet.url);
  assert.equal(script.crossOrigin, undefined); assert.equal(script.integrity, undefined); assert.equal(script.type, undefined);
  assert.equal(script.referrerPolicy, 'no-referrer');
});

test('only the eight approved Release tags pass both readers and the frame policy', async () => {
  const html = await readFile(new URL('../../scores/library/jiumeng/vault/chunk-loader.html', import.meta.url), 'utf8');
  const allowed = ['20261202', '20261204'].flatMap(day => [1, 2, 3, 4].map(index => `jiumeng-vault-${day}-0${index}`));
  const policy = [...html.matchAll(/https:\/\/github\.com\/Taitai2025\/taitai2025\.github\.io\/releases\/download\/([^/]+)\//g)].map(match => match[1]);
  assert.deepEqual(policy, allowed);
  for (const tag of [...allowed, 'jiumeng-vault-20261203-01', 'jiumeng-vault-20261204-05', 'jiumeng-anything-01']) {
    const harness = loaderHarness();
    const url = harness.packet.url.replace('jiumeng-vault-20261202-01', tag);
    harness.send({...harness.packet, url});
    if (allowed.includes(tag)) {
      assert.equal(validateChunkUrl(url, harness.packet.fileId, 0), url);
      assert.equal(harness.scripts[0].src, url);
    } else {
      assert.throws(() => validateChunkUrl(url, harness.packet.fileId, 0), {name: 'VaultFormatError'});
      assert.equal(harness.scripts.length, 0);
    }
  }
});

test('loader returns only a canonical, exactly-sized ciphertext to the exact HTTPS parent', () => {
  const harness = loaderHarness(); harness.send();
  harness.window.__jiumengChunk(harness.packet.fileId, 0, Buffer.from(small.ciphertext[0]).toString('base64'));
  assert.equal(harness.messages.length, 1);
  const [message, target, transfer] = harness.messages[0];
  assert.equal(message.type, 'jiumeng-vault-chunk'); assert.equal(target, VAULT_ORIGIN);
  assert.equal(transfer[0], message.ciphertext);
  assert.deepEqual(new Uint8Array(message.ciphertext), small.ciphertext[0]);
  assert.equal('key' in message, false);
  assert.equal(harness.timers.size, 0);
  assert.equal(harness.scripts[0].removed, true);
  harness.window.__jiumengChunk(harness.packet.fileId, 0, 'bad');
  assert.equal(harness.messages.length, 1);
});

test('loader rejects altered callback identity, noncanonical padding, truncated data and script failure', () => {
  const base64 = Buffer.from(small.ciphertext[0]).toString('base64');
  const alphabet = 'ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/';
  const lastPosition = base64.length - 2;
  const badPadding = base64.slice(0, lastPosition) + alphabet[alphabet.indexOf(base64[lastPosition]) | 1] + '=';
  for (const [fileId, index, data] of [
    ['b'.repeat(32), 0, base64], [small.descriptor.fileId, 1, base64],
    [small.descriptor.fileId, 0, badPadding], [small.descriptor.fileId, 0, base64.slice(0, -4)],
    [small.descriptor.fileId, 0, '*'.repeat(base64.length)],
  ]) {
    const harness = loaderHarness(); harness.send();
    harness.window.__jiumengChunk(fileId, index, data);
    assert.equal(harness.messages[0][0].type, 'jiumeng-vault-error');
    assert.equal('ciphertext' in harness.messages[0][0], false);
  }
  for (const event of ['onerror', 'onload']) {
    const harness = loaderHarness(); harness.send(); harness.scripts[0][event]();
    assert.equal(harness.messages[0][0].type, 'jiumeng-vault-error');
  }
});

test('loader document blocks network APIs, embeds, forms and inline handlers and has no inline executable code', async () => {
  const html = await readFile(new URL('../../scores/library/jiumeng/vault/chunk-loader.html', import.meta.url), 'utf8');
  for (const policy of ["default-src 'none'", "connect-src 'none'", "form-action 'none'", "frame-src 'none'", "script-src-attr 'none'", "worker-src 'none'"]) assert.ok(html.includes(policy));
  assert.match(html, /<script src="\.\/chunk-loader\.js\?v=[0-9a-f]{12}" defer><\/script>/);
  assert.equal(/srcdoc|allow-same-origin|unsafe-inline|unsafe-eval/.test(html), false);
});
