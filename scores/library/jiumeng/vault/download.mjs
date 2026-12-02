import {sha256} from './vendor/noble-hashes/sha2.js';

const ROOT = '/scores/library/jiumeng/';
const MAX_BLOB_BYTES = 64 * 1024 * 1024;
const MAX_FILE_BYTES = 2 ** 31 - 1;
const hex = bytes => Array.from(bytes, value => value.toString(16).padStart(2, '0')).join('');
const abortError = () => new DOMException('下载已取消。', 'AbortError');

export function safeFilename(value) {
  let name = String(value || 'score.pdf').replace(/[\u0000-\u001f\u007f/\\<>:"|?*]/g, '_').replace(/[. ]+$/g, '').trim();
  if (!name.toLowerCase().endsWith('.pdf')) name += '.pdf';
  let stem = name.slice(0, -4);
  while (new TextEncoder().encode(stem).length > 220) stem = [...stem].slice(0, -1).join('');
  return (stem || 'score') + '.pdf';
}

function validateOptions({bytes, sha256: digest}) {
  if (!Number.isSafeInteger(bytes) || bytes < 1 || bytes > MAX_FILE_BYTES || !/^[a-f0-9]{64}$/.test(digest || '')) {
    throw new Error('下载文件信息不完整，请重新进入总谱库。');
  }
}

export async function* verifiedChunks(reader, options) {
  validateOptions(options);
  const {bytes, sha256: expected, signal, onProgress} = options;
  const hash = sha256.create();
  let received = 0;
  let lastChunk;
  try {
    for await (const chunk of reader.streamChunks()) {
      if (signal?.aborted) throw abortError();
      if (!(chunk instanceof Uint8Array) || chunk.byteLength < 1 || received + chunk.byteLength > bytes) {
        throw new Error('下载数据长度不符，文件未保存完成。');
      }
      hash.update(chunk);
      received += chunk.byteLength;
      onProgress?.({loaded: received, total: bytes});
      // Keep the final block until the full checksum succeeds. A browser may
      // finish a Content-Length response as soon as all promised bytes arrive.
      if (lastChunk) yield lastChunk;
      lastChunk = chunk;
    }
    if (signal?.aborted) throw abortError();
    if (received !== bytes || hex(hash.digest()) !== expected) throw new Error('文件校验未通过，请重新下载。');
    yield lastChunk;
  } finally { lastChunk = undefined; hash.destroy(); }
}

function saveBlob(blob, filename) {
  const url = URL.createObjectURL(blob);
  const link = document.createElement('a');
  link.href = url; link.download = filename; link.hidden = true;
  document.body.appendChild(link); link.click(); link.remove();
  setTimeout(() => URL.revokeObjectURL(url), 60000);
}

async function blobDownload(reader, options) {
  if (options.bytes > MAX_BLOB_BYTES) throw new Error('当前浏览器暂不支持大文件下载。请用新版 Chrome 或 Edge 打开此页面后重试。');
  const chunks = [];
  try {
    for await (const chunk of verifiedChunks(reader, options)) chunks.push(chunk);
    if (options.signal?.aborted) throw abortError();
    saveBlob(new Blob(chunks, {type: 'application/pdf'}), options.filename);
    return {method: 'blob', verified: true, bytes: options.bytes};
  } finally { chunks.length = 0; }
}

let registrationPromise;
async function waitForDownloadControl(worker) {
  const expected = new URL(ROOT + 'download-sw.js', window.location.href).href;
  const controlled = () => navigator.serviceWorker.controller?.scriptURL === expected
    && navigator.serviceWorker.controller.state === 'activated'
    && (navigator.serviceWorker.controller === worker || worker.state === 'redundant');
  if (!controlled()) {
    await new Promise((resolve, reject) => {
      const timer = setTimeout(() => finish(new Error('Download worker did not control this page')), 20000);
      function finish(error) {
        clearTimeout(timer);
        navigator.serviceWorker.removeEventListener('controllerchange', changed);
        error ? reject(error) : resolve();
      }
      function changed() {if (controlled()) finish();}
      navigator.serviceWorker.addEventListener('controllerchange', changed);
      changed();
    });
  }
  return navigator.serviceWorker.controller || worker;
}

async function downloadWorker() {
  if (!('serviceWorker' in navigator) || !window.isSecureContext) return Promise.reject(new Error('Streaming download is unavailable'));
  if (registrationPromise) {
    const previous = await registrationPromise;
    if (previous.state !== 'redundant') return waitForDownloadControl(previous);
    // skipWaiting may replace a worker while this page remains open.
    registrationPromise = undefined;
  }
  registrationPromise = (async () => {
    const registration = await navigator.serviceWorker.register(ROOT + 'download-sw.js', {scope: ROOT, updateViaCache: 'none'});
    const worker = registration.installing || registration.waiting || registration.active;
    if (!worker) throw new Error('Download worker did not start');
    if (worker.state === 'activated') return worker;
    await new Promise((resolve, reject) => {
      const timer = setTimeout(() => finish(new Error('Download worker activation timed out')), 20000);
      function finish(error) { clearTimeout(timer); worker.removeEventListener('statechange', change); error ? reject(error) : resolve(); }
      function change() {
        if (worker.state === 'activated') finish();
        else if (worker.state === 'redundant') finish(new Error('Download worker was replaced'));
      }
      worker.addEventListener('statechange', change); change();
    });
    return registration.active || worker;
  })().catch(error => { registrationPromise = undefined; throw error; });
  return waitForDownloadControl(await registrationPromise);
}

async function streamDownload(worker, reader, options) {
  const token = hex(crypto.getRandomValues(new Uint8Array(32)));
  const channel = new MessageChannel();
  const port = channel.port1;
  const iterator = verifiedChunks(reader, options)[Symbol.asyncIterator]();
  let started = false, pending = false, sequence = 0, settled = false, timer, frame;
  return await new Promise((resolve, reject) => {
    function finish(error, result) {
      if (settled) return;
      settled = true; clearTimeout(timer);
      options.signal?.removeEventListener('abort', cancel);
      window.removeEventListener('pagehide', cancel);
      if (error) { try { port.postMessage({type: 'abort'}); } catch {} }
      port.close();
      if (frame) {
        const completedFrame = frame;
        frame = undefined;
        // Retain the navigation until the browser has received the full stream.
        if (error) completedFrame.remove();
        else setTimeout(() => completedFrame.remove(), 1000);
      }
      Promise.resolve(iterator.return?.()).catch(() => {});
      error ? reject(error) : resolve(result);
    }
    function cancel() { finish(abortError()); }
    function armTimeout(ms) { clearTimeout(timer); timer = setTimeout(() => finish(new Error('下载连接已中断，请重新下载。')), ms); }
    port.onmessage = async event => {
      const message = event.data;
      if (settled || !message || typeof message !== 'object') return;
      if (message.type === 'registered') {
        if (started) return finish(new Error('下载通道状态异常。'));
        started = true;
        armTimeout(150000);
        // Chromium bypasses a Service Worker for <a download> requests. A
        // normal same-origin navigation reaches its fetch handler instead.
        frame = document.createElement('iframe');
        frame.hidden = true;
        frame.title = 'PDF 下载';
        frame.setAttribute('aria-hidden', 'true');
        frame.referrerPolicy = 'no-referrer';
        frame.src = ROOT + 'downloads/' + token;
        document.body.appendChild(frame);
      } else if (message.type === 'pull') {
        if (!started || pending || message.sequence !== sequence) return finish(new Error('下载顺序异常，请重试。'));
        pending = true; armTimeout(150000);
        try {
          const next = await iterator.next();
          if (settled) return;
          if (next.done) {
            port.postMessage({type: 'end', sequence, bytes: options.bytes, digest: options.sha256});
          } else {
            const chunk = next.value;
            // Own a tightly bounded transfer buffer; do not detach the reader's cache.
            const buffer = chunk.buffer.slice(chunk.byteOffset, chunk.byteOffset + chunk.byteLength);
            port.postMessage({type: 'chunk', sequence, buffer}, [buffer]);
            sequence += 1;
          }
        } catch (error) { finish(error); }
        finally { pending = false; }
      } else if (message.type === 'complete') {
        finish(null, {method: 'stream', verified: true, bytes: options.bytes});
      } else if (message.type === 'cancelled') {
        finish(abortError());
      } else if (message.type === 'error') {
        const error = new Error('下载连接未完成，请重新下载。');
        if (['timeout','protocol','size','checksum','channel','client',
          'registration-reader','registration-token','registration-filename','registration-bytes','registration-digest','registration-capacity'].includes(message.code)) error.code = message.code;
        finish(error);
      }
    };
    port.onmessageerror = () => finish(new Error('下载通道已断开。'));
    port.start();
    options.signal?.addEventListener('abort', cancel, {once: true});
    window.addEventListener('pagehide', cancel, {once: true});
    if (options.signal?.aborted) return cancel();
    armTimeout(20000);
    try {
      worker.postMessage({type: 'jiumeng-register-download', token, filename: options.filename, bytes: options.bytes, sha256: options.sha256}, [channel.port2]);
    } catch (error) { channel.port2.close(); finish(error); }
  });
}

/** Uses a dedicated reader. It is disposed when downloading finishes or fails. */
export async function downloadPdf(reader, supplied) {
  const options = {...supplied, filename: safeFilename(supplied.filename)};
  validateOptions(options);
  try {
    if (options.signal?.aborted) throw abortError();
    let worker;
    try { worker = await downloadWorker(); }
    catch { return await blobDownload(reader, options); }
    // Once a stream starts, never silently start a second download as fallback.
    return await streamDownload(worker, reader, options);
  } finally { reader.dispose(); }
}
