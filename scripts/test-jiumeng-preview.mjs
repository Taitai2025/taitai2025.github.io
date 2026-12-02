// Preview regressions: no PDF buffering, safe native fallback, cancellation,
// and the same original download after filtering or a failed connection.
import assert from 'node:assert/strict';
import {execFileSync} from 'node:child_process';
import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
import {createRequire} from 'node:module';
import test from 'node:test';

const require = createRequire(import.meta.url);
const {JSDOM, VirtualConsole} = require('jsdom');
const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const origin = 'https://guoyue-pdf-preview.yangshutai51.chatgpt.site';
const previewCode = fs.readFileSync(path.join(root, 'scores/library/jiumeng/preview.js'), 'utf8');
const catalogCode = fs.readFileSync(path.join(root, 'scores/library/jiumeng/catalog.js'), 'utf8');
const published = JSON.parse(fs.readFileSync(path.join(root, 'scores/library/jiumeng/catalog.json'), 'utf8'));
const fixture = {...published, items: published.items.slice(0, 27)};
const render = (data, previewOrigin = origin) => execFileSync('python3', ['-c',
  'import json,sys;sys.dont_write_bytecode=True;sys.path.insert(0,"scripts");import jiumeng_full_scores as j;p=json.load(sys.stdin);print(j.render(p["data"],preview_origin=p["origin"]))',
], {cwd: root, input: JSON.stringify({data, origin: previewOrigin}), encoding: 'utf8',
  stdio: ['pipe', 'pipe', 'pipe'], maxBuffer: 16 * 1024 * 1024});
const html = render(fixture);
const tick = () => new Promise(resolve => setImmediate(resolve));
const deferred = () => {
  let resolve, reject;
  const promise = new Promise((yes, no) => { resolve = yes; reject = no; });
  return {promise, resolve, reject};
};
const responseFor = (record, {status = 200, bytes = record.bytes, type = 'application/pdf', redirected = false} = {}) => ({
  status, redirected,
  headers: new Map([['content-length', String(bytes)], ['content-type', type]]),
  arrayBuffer() { throw new Error('The preview must never buffer PDF bytes'); },
  blob() { throw new Error('The preview must never buffer PDF bytes'); },
});

function surface({pdfViewerEnabled = true, dialogSupported = true, fetcher, filters = true, manualTimeout = false,
  viewportWidth = 1024, matchMediaSupported = true} = {}) {
  const errors = [];
  const virtualConsole = new VirtualConsole();
  virtualConsole.on('jsdomError', error => errors.push(error.message));
  const dom = new JSDOM(html, {url: 'https://taitai2025.github.io/scores/library/jiumeng/',
    runScripts: 'outside-only', virtualConsole});
  const w = dom.window;
  const calls = [];
  const timers = new Map();
  if (manualTimeout) {
    w.setTimeout = callback => { const id = timers.size + 1; timers.set(id, callback); return id; };
    w.clearTimeout = id => timers.delete(id);
  }
  Object.defineProperty(w.navigator, 'pdfViewerEnabled', {value: pdfViewerEnabled});
  w.matchMedia = matchMediaSupported ? query => {
    const minimum = /^\(min-width:\s*(\d+)px\)$/.exec(query);
    return {media: query, matches: !!minimum && viewportWidth >= Number(minimum[1])};
  } : undefined;
  w.HTMLElement.prototype.scrollIntoView = function () {};
  if (dialogSupported) {
    w.HTMLDialogElement.prototype.showModal = function () { this.open = true; };
    w.HTMLDialogElement.prototype.close = function () { this.open = false; this.dispatchEvent(new w.Event('close')); };
  } else w.HTMLDialogElement.prototype.showModal = undefined;
  w.fetch = (url, options) => {
    calls.push({url, options});
    if (fetcher) return fetcher(url, options, calls.length);
    const record = published.items.find(item => url.endsWith('/' + item.id));
    return Promise.resolve(responseFor(record));
  };
  if (filters) w.eval(catalogCode);
  w.eval(previewCode);
  const q = selector => w.document.querySelector(selector);
  const all = selector => [...w.document.querySelectorAll(selector)];
  const click = (link = q('[data-jfs-preview]'), flags = {}) => {
    const event = new w.MouseEvent('click', {bubbles: true, cancelable: true, ...flags});
    // dispatchEvent reports whether enhancement takes ownership. Prevent the
    // native test harness from trying a real navigation after unhandled clicks.
    let handled;
    w.document.addEventListener('click', e => { handled = e.defaultPrevented; e.preventDefault(); }, {once: true});
    link.dispatchEvent(event);
    return handled;
  };
  return {w, q, all, calls, click, expire() { for (const callback of [...timers.values()]) callback(); }, close() {
    if (q('.jfs-preview-dialog')?.open) q('.jfs-preview-dialog').close();
    assert.deepEqual(errors, []);
    dom.window.close();
  }};
}

test('every published PDF has a stable preview link beside its unchanged download without JavaScript', () => {
  const dom = new JSDOM(render(published));
  const d = dom.window.document;
  assert.equal(d.querySelectorAll('[data-jfs-preview]').length, published.items.length);
  assert.equal(d.querySelectorAll('[data-jfs-preview]').length, 719);
  for (const record of published.items) {
    const row = d.getElementById('score-' + record.id);
    const preview = row.querySelector('[data-jfs-preview]');
    assert.equal(preview.href, origin + '/pdf/' + record.id);
    assert.equal(preview.target, '_blank');
    assert.equal(preview.rel, 'noopener');
    assert.equal(Number(preview.dataset.pdfBytes), record.bytes);
    assert.equal(row.querySelector('.jfs-download').href, record.pdfUrl);
  }
  assert.equal(d.querySelector('iframe'), null);
  const template = d.querySelector('[data-jfs-pdf-preview]');
  assert.equal(template.content.querySelector('iframe').hasAttribute('src'), false);
  assert.equal(template.content.querySelector('input'), null);
  dom.window.close();
});

test('click checks headers only, then lets the native reader stream the encrypted PDF', async () => {
  const s = surface();
  try {
    assert.equal(s.calls.length, 0);
    const preview = s.q('[data-jfs-preview]');
    const original = preview.closest('[data-score-id]').querySelector('.jfs-download').href;
    assert.equal(s.click(preview), true);
    await tick();
    assert.equal(s.calls.length, 1);
    assert.equal(s.calls[0].options.method, 'HEAD');
    assert.equal(s.calls[0].options.credentials, 'omit');
    assert.equal(s.calls[0].options.redirect, 'error');
    const dialog = s.q('.jfs-preview-dialog');
    const frame = dialog.querySelector('iframe');
    assert.equal(dialog.open, true);
    assert.equal(frame.hidden, false);
    assert.equal(frame.src, preview.href);
    assert.equal(frame.hasAttribute('sandbox'), false);
    assert.equal(dialog.querySelector('[data-jfs-pdf-download]').href, original);
    assert.equal(dialog.querySelector('[data-jfs-pdf-new-tab]').href, preview.href);
    assert.match(s.q('#jfs-pdf-status').textContent, /原有打开密码/);
    assert.doesNotMatch(s.q('#jfs-pdf-status').textContent, /加载完成|已解锁|已校验/);
    assert.equal(dialog.querySelector('input'), null);
    assert.equal(preview.closest('[data-score-id]').querySelector('.jfs-download').href, original);
  } finally { s.close(); }
});

test('failed, mismatched, or redirected HEAD never attaches an iframe and retains both fallback links', async () => {
  for (const fail of ['network', 'status', 'bytes', 'type', 'redirect']) {
    const s = surface({fetcher(url) {
      if (fail === 'network') return Promise.reject(new Error('Unavailable'));
      const record = published.items.find(item => url.endsWith('/' + item.id));
      return Promise.resolve(responseFor(record, {
        status: fail === 'status' ? 503 : 200,
        bytes: fail === 'bytes' ? record.bytes + 1 : record.bytes,
        type: fail === 'type' ? 'text/html' : 'application/pdf',
        redirected: fail === 'redirect',
      }));
    }});
    try {
      const link = s.q('[data-jfs-preview]');
      const original = link.closest('[data-score-id]').querySelector('.jfs-download').href;
      s.click(link);
      await tick();
      assert.equal(s.q('iframe').hasAttribute('src'), false, fail);
      assert.equal(s.q('iframe').hidden, true, fail);
      assert.match(s.q('#jfs-pdf-status').textContent, /暂时无法在线预览/);
      assert.equal(s.q('[data-jfs-pdf-download]').href, original);
      assert.equal(s.q('[data-jfs-pdf-new-tab]').href, link.href);
      assert.equal(s.q('.jfs-preview-dialog').hasAttribute('aria-busy'), false);
    } finally { s.close(); }
  }
});

test('closing cancels pending availability checks and a late response cannot overwrite the next score', async () => {
  const pending = [];
  const s = surface({fetcher() { const job = deferred(); pending.push(job); return job.promise; }});
  try {
    const [first, second] = s.all('[data-jfs-preview]');
    first.focus();
    s.click(first);
    s.q('.jfs-preview-dialog').close();
    assert.equal(s.calls[0].options.signal.aborted, true);
    assert.equal(s.w.document.activeElement, first);
    assert.equal(s.q('iframe').hasAttribute('src'), false);
    s.click(second);
    s.q('.jfs-preview-dialog').dispatchEvent(new s.w.Event('close'));
    assert.equal(s.calls[1].options.signal.aborted, false);
    pending[0].resolve(responseFor(fixture.items[0]));
    await tick();
    assert.equal(s.q('iframe').hasAttribute('src'), false);
    assert.equal(s.q('#jfs-pdf-title').textContent, fixture.items[1].title);
    pending[1].resolve(responseFor(fixture.items[1]));
    await tick();
    assert.equal(s.q('iframe').src, second.href);
    s.q('.jfs-preview-dialog').close();
    assert.equal(s.q('iframe').hasAttribute('src'), false);
    assert.equal(s.w.document.activeElement, second);
  } finally { s.close(); }
});

test('a stalled HEAD ends with a usable fallback instead of an indefinite loading state', async () => {
  const s = surface({manualTimeout: true, fetcher(_url, options) {
    return new Promise((_resolve, reject) => options.signal.addEventListener('abort', () => reject(new Error('Aborted'))));
  }});
  try {
    s.click();
    assert.equal(s.q('.jfs-preview-dialog').getAttribute('aria-busy'), 'true');
    s.expire();
    await tick();
    assert.equal(s.calls[0].options.signal.aborted, true);
    assert.equal(s.q('iframe').hasAttribute('src'), false);
    assert.match(s.q('#jfs-pdf-status').textContent, /暂时无法在线预览/);
    assert.equal(s.q('.jfs-preview-dialog').hasAttribute('aria-busy'), false);
    assert.equal(s.q('[data-jfs-pdf-download]').href, fixture.items[0].pdfUrl);
  } finally { s.close(); }
});

test('pagination and filtering keep preview working for records that were initially detached', async () => {
  const s = surface();
  try {
    assert.equal(s.all('[data-score-id]').length, 24);
    s.q('[data-jfs-next]').click();
    const preview = s.q('[data-jfs-preview]');
    assert.equal(preview.closest('[data-score-id]').dataset.scoreId, fixture.items[24].id);
    s.click(preview);
    await tick();
    assert.equal(s.q('iframe').src, origin + '/pdf/' + fixture.items[24].id);
    s.q('.jfs-preview-dialog').close();
    const search = s.q('[name="q"]');
    search.value = fixture.items[26].id;
    search.dispatchEvent(new s.w.Event('input', {bubbles: true}));
    s.click();
    await tick();
    assert.equal(s.q('iframe').src, origin + '/pdf/' + fixture.items[26].id);
    assert.equal(s.q('[data-jfs-pdf-download]').href, fixture.items[26].pdfUrl);
  } finally { s.close(); }
});

test('narrow screens use the full native reading page without HEAD or a clipped password dialog', async () => {
  for (const viewportWidth of [390, 639]) {
    const s = surface({viewportWidth});
    try {
      const link = s.q('[data-jfs-preview]');
      assert.equal(s.click(link), false);
      assert.equal(s.calls.length, 0);
      assert.equal(s.q('.jfs-preview-dialog'), null);
      assert.equal(link.href, origin + '/pdf/' + fixture.items[0].id);
      assert.equal(link.target, '_blank');
      assert.equal(s.q('.jfs-download').href, fixture.items[0].pdfUrl);
    } finally { s.close(); }
  }
  const wide = surface({viewportWidth: 640});
  try {
    assert.equal(wide.click(), true);
    await tick();
    assert.equal(wide.calls.length, 1);
    assert.equal(wide.q('.jfs-preview-dialog').open, true);
  } finally { wide.close(); }
});

test('unsupported readers and modified clicks retain a direct new-tab link with no HEAD request', () => {
  for (const options of [{pdfViewerEnabled: false}, {dialogSupported: false}, {pdfViewerEnabled: null}, {matchMediaSupported: false}]) {
    const s = surface(options);
    try {
      assert.equal(s.click(), false);
      assert.equal(s.calls.length, 0);
      assert.equal(s.q('.jfs-preview-dialog'), null);
      assert.equal(s.q('[data-jfs-preview]').target, '_blank');
    } finally { s.close(); }
  }
  const s = surface();
  try {
    assert.equal(s.click(undefined, {ctrlKey: true}), false);
    assert.equal(s.click(undefined, {metaKey: true}), false);
    assert.equal(s.calls.length, 0);
  } finally { s.close(); }
});

test('unapproved origins, private-source links and altered record paths cannot become preview requests', () => {
  for (const bad of ['https://drive.google.com', origin + '/pdf', origin + '?token=private',
    'http://guoyue-pdf-preview.yangshutai51.chatgpt.site', 'https://user:secret@guoyue-pdf-preview.yangshutai51.chatgpt.site']) {
    assert.throws(() => render(fixture, bad));
  }
  for (const mutate of [
    s => { s.q('[data-jfs-preview]').href = 'https://example.com/pdf/' + fixture.items[0].id; },
    s => { s.q('[data-jfs-preview]').href += '?url=https://example.com/file.pdf'; },
    s => { s.q('[data-jfs-preview]').href = origin + '/pdf/' + fixture.items[1].id; },
    s => { s.q('.jfs-download').href = 'https://drive.google.com/file/d/private/view'; },
  ]) {
    const s = surface();
    try { mutate(s); assert.equal(s.click(), true); assert.equal(s.calls.length, 0); assert.equal(s.q('.jfs-preview-dialog'), null); }
    finally { s.close(); }
  }
});
