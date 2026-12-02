import assert from 'node:assert/strict';
import test from 'node:test';
import {createHash} from 'node:crypto';
import {readFile} from 'node:fs/promises';
import {MessageChannel} from 'node:worker_threads';
import {setImmediate as immediate} from 'node:timers/promises';
import vm from 'node:vm';

const ORIGIN = 'https://taitai2025.github.io';
const ROOT = '/scores/library/jiumeng/';

function installGlobals(values) {
  const previous = new Map(Object.keys(values).map(name => [name, Object.getOwnPropertyDescriptor(globalThis, name)]));
  for (const [name, value] of Object.entries(values)) Object.defineProperty(globalThis, name, {value, writable: true, configurable: true});
  return () => {
    for (const [name, descriptor] of previous) {
      if (descriptor) Object.defineProperty(globalThis, name, descriptor);
      else delete globalThis[name];
    }
  };
}

test('downloads wait for page control and select the new active worker after replacement', async () => {
  const bytes = Uint8Array.from([37, 80, 68, 70, 45, 100, 101, 109, 111]);
  const digest = createHash('sha256').update(bytes).digest('hex');
  const ports = [], downloads = [], frames = [];
  let registrations = 0, disposed = 0;
  function worker(name) {
    return {name, state: 'activated', scriptURL: ORIGIN + ROOT + 'download-sw.js', received: [], postMessage(message, [port]) {
      assert.notEqual(this.state, 'redundant', 'download must not address the replaced worker');
      assert.equal(message.type, 'jiumeng-register-download');
      this.received.push(message); ports.push(port);
      let sequence = 0;
      const chunks = [];
      port.onmessage = event => {
        const value = event.data;
        if (value.type === 'chunk') {
          assert.equal(value.sequence, sequence);
          chunks.push(new Uint8Array(value.buffer));
          sequence += 1;
          port.postMessage({type: 'pull', sequence});
        } else if (value.type === 'end') {
          assert.equal(value.sequence, sequence);
          assert.equal(value.digest, digest);
          assert.deepEqual(Buffer.concat(chunks), Buffer.from(bytes));
          port.postMessage({type: 'complete'});
        } else if (value.type === 'abort') {
          port.close();
        } else assert.fail('unexpected download message');
      };
      port.start();
      port.postMessage({type: 'registered'});
      port.postMessage({type: 'pull', sequence});
    }};
  }
  const oldWorker = worker('old');
  const newWorker = worker('new');
  let currentWorker = oldWorker;
  let currentController = null;
  const window = Object.assign(new EventTarget(), {isSecureContext: true, location: new URL(ORIGIN + ROOT)});
  const serviceWorker = Object.assign(new EventTarget(), {async register(url, options) {
      registrations += 1;
      assert.equal(url, ROOT + 'download-sw.js');
      assert.equal(options.scope, ROOT);
      return {active: currentWorker, scope: ORIGIN + ROOT};
    }});
  Object.defineProperties(serviceWorker, {
    controller: {get() { return currentController; }},
    ready: {get() { return Promise.resolve({active: currentWorker, scope: ORIGIN + ROOT}); }},
  });
  const restore = installGlobals({window, MessageChannel,
    navigator: {serviceWorker},
    document: {baseURI: ORIGIN + ROOT, body: {appendChild(element) {
      if (element.tagName === 'IFRAME') {
        frames.push(element);
        downloads.push(element.src);
      }
    }}, createElement(tag) {
      assert.ok(tag === 'a' || tag === 'iframe');
      return {tagName: tag.toUpperCase(), attributes: {},
        setAttribute(key, value) { this.attributes[key] = value; },
        click() { downloads.push(this.href); }, remove() { this.removed = true; }};
    }},
  });
  try {
    // Fresh module state isolates this test from the application's worker cache.
    const {downloadPdf} = await import('../../scores/library/jiumeng/vault/download.mjs?worker-lifecycle-test');
    const reader = () => ({async *streamChunks() { yield bytes.slice(); }, dispose() { disposed += 1; }});
    const options = {filename: 'public-synthetic-test.pdf', bytes: bytes.length, sha256: digest};
    const firstDownload = downloadPdf(reader(), options);
    await immediate();
    assert.equal(registrations, 1);
    assert.equal(oldWorker.received.length, 0, 'an active but non-controlling worker is not enough');
    assert.equal(downloads.length, 0);
    currentController = oldWorker;
    serviceWorker.dispatchEvent(new Event('controllerchange'));
    const first = await firstDownload;
    assert.equal(first.method, 'stream');
    assert.equal(oldWorker.received.length, 1);
    assert.equal(registrations, 1);

    oldWorker.state = 'redundant';
    currentWorker = newWorker;
    currentController = newWorker;
    const second = await downloadPdf(reader(), options);
    assert.equal(second.method, 'stream');
    assert.equal(oldWorker.received.length, 1);
    assert.equal(newWorker.received.length, 1);
    assert.equal(registrations, 2);
    assert.equal(disposed, 2);
    assert.equal(downloads.length, 2);
    // Streaming navigation uses a persistent iframe; only Blob fallbacks may
    // use the anchor download attribute, which can bypass SW fetch handling.
    assert.equal(frames.length, 2);
    assert.ok(frames.every(frame => frame.hidden && !frame.removed));
    assert.ok(frames.every(frame => !Object.hasOwn(frame.attributes, 'sandbox')));
  } finally {
    for (const port of ports) port.close();
    restore();
  }
});

test('a delivered chunk retains an idle deadline that clears a stalled task and errors its stream without parent activity', async () => {
  const source = await readFile(new URL('../../scores/library/jiumeng/download-sw.js', import.meta.url), 'utf8');
  const handlers = new Map(), timers = new Map(), lifetimes = [];
  let serial = 0;
  const client = {id: 'synthetic-reader-client', url: ORIGIN + ROOT};
  const self = {location: {origin: ORIGIN}, clients: {async get(id) { return id === client.id ? client : undefined; }},
    addEventListener(type, callback) { handlers.set(type, callback); }};
  vm.runInNewContext(source, {
    self, URL, Request, Response, Headers, ReadableStream, Uint8Array, ArrayBuffer,
    setTimeout(callback, milliseconds) { const id = ++serial; timers.set(id, {callback, milliseconds}); return id; },
    clearTimeout(id) { timers.delete(id); },
  });
  const messages = [];
  const port = {closed: false, postMessage(message) { messages.push(message); }, start() {}, close() { this.closed = true; }};
  const token = 'a'.repeat(64);
  const lifetime = promise => lifetimes.push(promise);
  handlers.get('message')({source: client, ports: [port], waitUntil: lifetime,
    data: {type: 'jiumeng-register-download', token, filename: 'synthetic.pdf', bytes: 10, sha256: 'b'.repeat(64)}});
  assert.equal(messages[0].type, 'registered');

  async function fetchDownload() {
    let response;
    handlers.get('fetch')({request: new Request(ORIGIN + ROOT + 'downloads/' + token), clientId: client.id,
      respondWith(value) { response = value; }, waitUntil: lifetime});
    return await response;
  }
  const response = await fetchDownload();
  assert.equal(response.status, 200);
  await immediate();
  assert.deepEqual(messages.filter(message => message.type === 'pull').map(message => message.sequence), [0]);

  // Deliver one chunk, then simulate both a paused consumer and a vanished page:
  // no body.read(), no subsequent pull, no parent abort or further port message.
  port.onmessage({data: {type: 'chunk', sequence: 0, buffer: Uint8Array.from([1, 2, 3, 4]).buffer}});
  await immediate();
  assert.equal(messages.filter(message => message.type === 'pull').length, 1);
  assert.equal(timers.size, 1, 'the worker must retain its own timeout after enqueue');
  const timer = [...timers.values()][0];
  assert.equal(timer.milliseconds, 150000);
  const reader = response.body.getReader();
  const closed = assert.rejects(reader.closed, /Download interrupted/);
  timer.callback();
  await closed;
  await assert.rejects(reader.read(), /Download interrupted/);
  assert.equal(port.closed, true);
  assert.equal(messages.at(-1).type, 'error');
  assert.equal(timers.size, 0);
  await Promise.all(lifetimes);
  assert.equal((await fetchDownload()).status, 404, 'the timed-out token must no longer address a task');
});
