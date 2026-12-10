import { createHash, webcrypto } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { createRequire } from 'node:module';
import { test } from 'node:test';
import assert from 'node:assert/strict';

const require = createRequire(import.meta.url);
const { JSDOM, VirtualConsole } = require('jsdom');
const page = readFileSync(new URL('../scores/work/huahaoyueyuan/index.html', import.meta.url), 'utf8');
const script = readFileSync(new URL('../scores/part-pdf.js', import.meta.url), 'utf8');
const slug = 'huahaoyueyuan';
const raw = 'https://raw.githubusercontent.com/Taitai2025/taitai2025.github.io/score-pdf-files/';
const path = 'parts/huahaoyueyuan/minyue-jianpu-20261127-abcdef0123456789/0001.pdf';
const example = Uint8Array.from(Buffer.from('%PDF-1.7\nsynthetic fixture'));
const sha256 = createHash('sha256').update(example).digest('hex');
const settle = () => new Promise(resolve => setTimeout(resolve, 20));

function waitForPreview(window) {
  const status = window.document.querySelector('#part-pdf-status');
  assert.ok(status, 'the preview must have a status message');
  if (!status.textContent.startsWith('正在')) return Promise.resolve();
  return new Promise((resolve, reject) => {
    const observer = new window.MutationObserver(() => {
      if (status.textContent.startsWith('正在')) return;
      clearTimeout(timeout);
      observer.disconnect();
      resolve();
    });
    const timeout = setTimeout(() => {
      observer.disconnect();
      reject(new Error('The PDF preview did not reach a completed state'));
    }, 2_000);
    observer.observe(status, {childList: true, characterData: true, subtree: true});
  });
}

function setup({manifestStatus = 200, indexStatus = 200, pdfViewerEnabled = true,
  rejectPDF = false, corruptPDF = false, compact = false, pendingIndex = null, fastTimeout = false,
  digestBarrier = null, tag = 'minyue-jianpu-20261127'} = {}) {
  const dom = new JSDOM(page, {
    url: 'https://taitai2025.github.io/scores/work/huahaoyueyuan/',
    runScripts: 'outside-only',
    virtualConsole: new VirtualConsole(),
  });
  const { window } = dom;
  if (fastTimeout) {
    const delay = window.setTimeout.bind(window);
    window.setTimeout = (callback, time, ...args) => delay(callback, time === 12_000 ? 4 : time, ...args);
  }
  const parts = [...window.document.querySelectorAll('[data-filename]')];
  const [valid, wrongPages, wrongTag, wrongWork] = parts;
  const requestedPDF = path.replace('minyue-jianpu-20261127', tag);
  window.document.querySelector('[data-part-work]').dataset.partTags = tag;
  const asset = row => ({path: requestedPDF, sha256, bytes: example.length, pages: Number(row.dataset.partPages)});
  const manifest = {
    [slug]: {
      [valid.dataset.filename]: asset(valid),
      [wrongPages.dataset.filename]: {...asset(wrongPages), pages: -1},
      [wrongTag.dataset.filename]: {...asset(wrongTag), path: requestedPDF.replace(tag, 'minyue-jianpu-20261125')},
      [wrongWork.dataset.filename]: {...asset(wrongWork), path: requestedPDF.replace(slug, 'qin-bingmayong')},
    },
  };
  const stats = {calls: [], revoked: [], blob: null};
  Object.defineProperty(window.navigator, 'pdfViewerEnabled', {value: pdfViewerEnabled});
  window.matchMedia = () => ({matches: compact});
  Object.defineProperty(window.crypto, 'subtle', {value: digestBarrier ? {
    async digest(...args) {
      await digestBarrier();
      return webcrypto.subtle.digest(...args);
    },
  } : webcrypto.subtle});
  window.HTMLDialogElement.prototype.showModal = function () { this.open = true; };
  window.URL.createObjectURL = blob => {
    stats.blob = blob;
    return 'blob:https://taitai2025.github.io/test-pdf';
  };
  window.URL.revokeObjectURL = url => stats.revoked.push(url);
  window.fetch = async (url, options) => {
    stats.calls.push({url, options});
    if (url.endsWith(`direct-parts/${slug}/${tag}.json`)) {
      const status = pendingIndex ? await pendingIndex(options.signal) : indexStatus;
      return {ok: status === 200, json: async () => manifest};
    }
    if (url.endsWith('direct-parts.json')) {
      return {ok: manifestStatus === 200, json: async () => manifest};
    }
    assert.equal(url, raw + requestedPDF);
    if (rejectPDF) throw new Error('simulated network failure');
    const data = example.slice();
    if (corruptPDF) data[data.length - 1] ^= 1;
    return {ok: true, arrayBuffer: async () => data.buffer};
  };
  window.eval(script);
  return {dom, window, valid, stats};
}

test('adds a link only for an indexed file in the current release', async () => {
  const {dom, window, valid, stats} = setup();
  await settle();
  assert.equal(window.document.querySelectorAll('[data-part-pdf-link]').length, 1);
  assert.equal(valid.querySelector('a').href, raw + path);
  assert.deepEqual(stats.calls.map(call => call.url), [
    raw + `scores/data/direct-parts/${slug}/minyue-jianpu-20261127.json`,
  ]);
  dom.window.close();
});

test('uses a PDF Blob for the native viewer, preserving bytes and filename', async () => {
  let releaseDigest;
  let markDigestStarted;
  const digestGate = new Promise(resolve => { releaseDigest = resolve; });
  const digestStarted = new Promise(resolve => { markDigestStarted = resolve; });
  const {dom, window, valid, stats} = setup({digestBarrier: () => {
    markDigestStarted();
    return digestGate;
  }});
  try {
    await settle();
    valid.querySelector('a').click();
    await digestStarted;
    const dialog = window.document.querySelector('dialog');
    const iframe = dialog.querySelector('iframe');
    assert.equal(iframe.hidden, true, 'unverified PDF bytes must remain hidden');
    assert.equal(stats.blob, null);
    releaseDigest();
    await waitForPreview(window);
    assert.equal(dialog.open, true);
    assert.equal(iframe.hidden, false);
    assert.match(iframe.src, /^blob:/);
    assert.equal(stats.blob.type, 'application/pdf');
    assert.equal(stats.blob.size, example.length);
    assert.equal(dialog.querySelector('[data-part-pdf-download]').download, valid.dataset.filename);
    assert.equal(dialog.querySelector('[data-part-pdf-new-tab]').href, iframe.src);
    assert.equal(dialog.querySelector('input'), null);
    dialog.open = false;
    dialog.dispatchEvent(new window.Event('close'));
    assert.deepEqual(stats.revoked, ['blob:https://taitai2025.github.io/test-pdf']);
  } finally {
    releaseDigest();
    dom.window.close();
  }
});

test('preserves the original download when fetch fails or bytes differ', async () => {
  for (const options of [{rejectPDF: true}, {corruptPDF: true}]) {
    const {dom, window, valid, stats} = setup(options);
    await settle();
    valid.querySelector('a').click();
    await waitForPreview(window);
    const dialog = window.document.querySelector('dialog');
    assert.equal(dialog.querySelector('iframe').hidden, true);
    assert.equal(dialog.querySelector('[data-part-pdf-download]').href, raw + path);
    assert.equal(stats.blob, null);
    dom.window.close();
  }
});

test('retains the direct link outside compact mode if the browser lacks a native PDF viewer', async () => {
  const {dom, window, valid, stats} = setup({pdfViewerEnabled: false});
  await settle();
  const event = new window.MouseEvent('click', {bubbles: true, cancelable: true});
  valid.querySelector('a').dispatchEvent(event);
  assert.equal(event.defaultPrevented, false);
  assert.equal(window.document.querySelector('dialog'), null);
  assert.equal(stats.calls.length, 1);
  dom.window.close();
});

test('compact mode preserves both original-file actions when the local reader fails to load', async () => {
  const {dom, window, valid, stats} = setup({compact: true, pdfViewerEnabled: false});
  await settle();
  const event = new window.MouseEvent('click', {bubbles: true, cancelable: true});
  valid.querySelector('a').dispatchEvent(event);
  assert.equal(event.defaultPrevented, true);
  await waitForPreview(window);
  const dialog = window.document.querySelector('dialog');
  assert.equal(dialog.open, true);
  assert.equal(dialog.querySelector('iframe').hidden, true);
  assert.equal(dialog.querySelector('input'), null);
  assert.match(dialog.querySelector('#part-pdf-status').textContent, /暂时打不开预览/);
  const download = dialog.querySelector('[data-part-pdf-download]');
  assert.equal(download.download, valid.dataset.filename);
  assert.equal(dialog.querySelector('[data-part-pdf-new-tab]').href, download.href);
  assert.equal(stats.blob.type, 'application/pdf');
  dialog.open = false;
  dialog.dispatchEvent(new window.Event('close'));
  assert.deepEqual(stats.revoked, [download.href]);
  dom.window.close();
});

test('falls back to the legacy index once if the narrower index was not published', async () => {
  const {dom, valid, stats} = setup({indexStatus: 404});
  await settle();
  assert.equal(valid.querySelector('a').href, raw + path);
  assert.deepEqual(stats.calls.map(call => call.url), [
    raw + `scores/data/direct-parts/${slug}/minyue-jianpu-20261127.json`,
    raw + 'scores/data/direct-parts.json',
  ]);
  dom.window.close();
});

test('a retained version opens its own copy of a part with the same name', async () => {
  const tag = 'minyue-jianpu-20261126';
  const {dom, valid, stats} = setup({tag, manifestStatus: 404});
  await settle();
  assert.equal(valid.querySelector('a').href, raw + path.replace('minyue-jianpu-20261127', tag));
  assert.deepEqual(stats.calls.map(call => call.url), [
    raw + `scores/data/direct-parts/${slug}/${tag}.json`,
  ]);
  dom.window.close();
});

test('leaves archive downloads visible when there is no release manifest', async () => {
  const {dom, window} = setup({manifestStatus: 404, indexStatus: 404});
  await settle();
  assert.equal(window.document.querySelectorAll('[data-part-pdf-link]').length, 0);
  assert.match(window.document.querySelector('#files a[href$=".zip"]').href, /\.zip$/);
  dom.window.close();
});


test('the link index explains pending and failed reads, then restores the original links on retry', async () => {
  let completeFirst;
  let reads = 0;
  const pendingIndex = signal => {
    assert.equal(signal.aborted, false);
    reads++;
    if (reads === 1) return new Promise(resolve => { completeFirst = resolve; });
    return Promise.resolve(200);
  };
  const {dom, window, valid, stats} = setup({pendingIndex, manifestStatus: 404});
  try {
    const doc = window.document;
    const state = doc.querySelector('[data-part-link-state]');
    const message = state.querySelector('[data-part-link-message]');
    const retry = state.querySelector('[data-part-link-retry]');
    assert.equal(state.hidden, false);
    assert.match(message.textContent, /正在读取/);
    assert.equal(retry.hidden, true);
    completeFirst(503);
    await settle();
    assert.match(message.textContent, /下载分谱压缩包/);
    assert.equal(retry.hidden, false);
    assert.ok([...doc.querySelectorAll('#voices a')].some(link => link.textContent === '下载本曲全集'));
    retry.click();
    retry.click();
    await settle();
    assert.equal(reads, 2);
    assert.equal(state.hidden, true);
    assert.equal(valid.querySelector('[data-part-pdf-link]').href, raw + path);
    assert.equal(stats.calls.filter(call => call.url.endsWith('direct-parts.json')).length, 1);
  } finally { dom.window.close(); }
});


test('the deadline aborts a blocked version index and leaves the legacy fallback available', async () => {
  let expired = false;
  const pendingIndex = signal => new Promise((resolve, reject) => {
    signal.addEventListener('abort', () => {expired = true; reject(signal.reason);}, {once: true});
  });
  const {dom, window, stats, valid} = setup({pendingIndex, fastTimeout: true});
  try {
    await settle();
    assert.equal(expired, true);
    assert.equal(stats.calls.filter(call => call.url.endsWith('direct-parts.json')).length, 1);
    assert.equal(valid.querySelector('[data-part-pdf-link]').href, raw + path);
    assert.equal(window.document.querySelector('[data-part-link-state]').hidden, true);
  } finally { dom.window.close(); }
});
