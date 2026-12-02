'use strict';
// This worker only streams one-time downloads; it never caches private content.
const ROOT = '/scores/library/jiumeng/';
const DOWNLOAD_PREFIX = ROOT + 'downloads/';
const MAX_CHUNK_BYTES = 8 * 1024 * 1024;
const tasks = new Map();

self.addEventListener('install', event => event.waitUntil(self.skipWaiting()));
self.addEventListener('activate', event => event.waitUntil(self.clients.claim()));

function isReader(client) {
  try {
    const url = new URL(client.url);
    return url.origin === self.location.origin && (url.pathname === ROOT || url.pathname === ROOT + 'index.html' || url.pathname === ROOT + 'vault/compatibility.html');
  } catch { return false; }
}

function responseHeaders(extra = {}) {
  return new Headers({'Cache-Control': 'private, no-store, max-age=0', 'X-Robots-Tag': 'noindex, nofollow, noarchive', 'X-Content-Type-Options': 'nosniff', ...extra});
}

function failResponse(status) {
  return new Response('下载会话已失效，请回到总谱库重新下载。', {status, headers: responseHeaders({'Content-Type': 'text/plain; charset=utf-8'})});
}

function dispose(task, reason, complete = false) {
  if (task.closed) return;
  task.closed = true;
  clearTimeout(task.timer);
  tasks.delete(task.token);
  if (!complete) {
    try { task.controller?.error(new Error('Download interrupted')); } catch {}
  }
  try { task.port.postMessage({type: complete ? 'complete' : reason === 'cancelled' ? 'cancelled' : 'error', code: reason}); } catch {}
  task.port.close();
  task.pending?.resolve(); task.pending = null;
  task.resolveDone();
}

function arm(task, milliseconds) {
  clearTimeout(task.timer);
  task.timer = setTimeout(() => dispose(task, 'timeout'), milliseconds);
}

self.addEventListener('message', event => {
  const data = event.data;
  if (!data || data.type !== 'jiumeng-register-download' || event.ports.length !== 1) return;
  const port = event.ports[0];
  const checks = {
    reader: isReader(event.source),
    token: /^[a-f0-9]{64}$/.test(data.token || ''),
    filename: typeof data.filename === 'string' && data.filename.length >= 1 && data.filename.length <= 255
      && !/[\r\n\u0000/\\]/.test(data.filename),
    bytes: Number.isSafeInteger(data.bytes) && data.bytes > 0 && data.bytes < 2 ** 31,
    digest: /^[a-f0-9]{64}$/.test(data.sha256 || ''),
    capacity: !tasks.has(data.token) && tasks.size < 3,
  };
  const rejected = Object.keys(checks).find(key => !checks[key]);
  if (rejected) { port.postMessage({type: 'error', code:'registration-' + rejected}); port.close(); return; }
  const task = {token: data.token, filename: data.filename, bytes: data.bytes, sha256: data.sha256,
    clientId: event.source.id, port, consumed: false, closed: false, count: 0, sequence: 0, pending: null};
  task.done = new Promise(resolve => { task.resolveDone = resolve; });
  tasks.set(task.token, task);
  event.waitUntil(task.done);
  port.onmessage = messageEvent => {
    const message = messageEvent.data;
    if (task.closed || !message || typeof message !== 'object') return;
    if (message.type === 'abort') return dispose(task, 'cancelled');
    if (!task.consumed || !task.pending || message.sequence !== task.sequence) return dispose(task, 'protocol');
    if (message.type === 'chunk') {
      const buffer = message.buffer;
      if (!(buffer instanceof ArrayBuffer) || buffer.byteLength < 1 || buffer.byteLength > MAX_CHUNK_BYTES || task.count + buffer.byteLength > task.bytes) return dispose(task, 'size');
      task.count += buffer.byteLength; task.sequence += 1;
      task.controller.enqueue(new Uint8Array(buffer));
      const pending = task.pending; task.pending = null;
      // A paused browser or a vanished reader may never request another block.
      arm(task, 150000); pending.resolve();
    } else if (message.type === 'end') {
      if (task.count !== task.bytes || message.bytes !== task.bytes || message.digest !== task.sha256) return dispose(task, 'checksum');
      task.controller.close();
      dispose(task, null, true);
    } else { dispose(task, 'protocol'); }
  };
  port.onmessageerror = () => dispose(task, 'channel');
  port.start(); arm(task, 30000);
  port.postMessage({type: 'registered'});
});

self.addEventListener('fetch', event => {
  const url = new URL(event.request.url);
  if (url.origin !== self.location.origin || !url.pathname.startsWith(DOWNLOAD_PREFIX)) return;
  event.respondWith((async () => {
    if (event.request.method !== 'GET' || url.search || url.hash) return failResponse(405);
    const token = url.pathname.slice(DOWNLOAD_PREFIX.length);
    if (!/^[a-f0-9]{64}$/.test(token)) return failResponse(404);
    const task = tasks.get(token);
    if (!task || task.closed || task.consumed) return failResponse(404);
    const client = await self.clients.get(task.clientId);
    if (!isReader(client) || (event.clientId && event.clientId !== task.clientId)) {
      dispose(task, 'client');
      return failResponse(403);
    }
    task.consumed = true; clearTimeout(task.timer);
    const stream = new ReadableStream({
      start(controller) { task.controller = controller; },
      pull() {
        if (task.closed) return;
        if (task.pending) return task.pending.promise;
        let resolve;
        const promise = new Promise(done => { resolve = done; });
        task.pending = {promise, resolve};
        arm(task, 150000);
        task.port.postMessage({type: 'pull', sequence: task.sequence});
        return promise;
      },
      cancel() { dispose(task, 'cancelled'); },
    }, {highWaterMark: 1});
    const name = encodeURIComponent(task.filename).replace(/['()*]/g, char => '%' + char.charCodeAt(0).toString(16).toUpperCase());
    event.waitUntil(task.done);
    return new Response(stream, {headers: responseHeaders({
      'Content-Type': 'application/pdf', 'Content-Length': String(task.bytes),
      'Content-Disposition': 'attachment; filename="score.pdf"; filename*=UTF-8\'\'' + name,
    })});
  })());
});
