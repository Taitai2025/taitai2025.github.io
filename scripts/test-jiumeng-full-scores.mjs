// Business-facing regression checks for the full-score finder; no network/browser.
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
const code = fs.readFileSync(path.join(root, 'scores/library/jiumeng/catalog.js'), 'utf8');
const fixture = {
  updatedAt: '2026-12-02', passwordProtected: true,
  collections: [{id: 'orchestra', title: '民族管弦乐合集'}, {id: 'solo', title: '独奏与协奏曲'}, {id: 'peng', title: '彭修文作品集'}],
  items: Array.from({length: 55}, (_, index) => {
    const i = index + 1, bv = 'BV' + String(i).padStart(10, '0');
    return {
      id: bv, title: `测试曲目${i}`, composer: i % 2 ? '张朝' : '彭修文',
      ensemble: i <= 40 ? '民族管弦乐' : '琵琶与民族管弦乐',
      resolution: i % 2 ? '4K（2160 × 3008）' : '1080P（1920 × 1080）',
      pages: 80 - i, bytes: 4000000 + i,
      collections: [{id: i <= 40 ? 'orchestra' : 'solo', sequence: 100 - i}, ...(i % 2 ? [{id: 'peng', sequence: i}] : [])],
      pdfUrl: `https://github.com/Taitai2025/taitai2025.github.io/releases/download/test/${bv}.pdf`,
      sourceUrl: `https://www.bilibili.com/video/${bv}/`,
      sourceTitle: i === 1 ? '【曲谱同步】张朝《测试曲目1》民族管弦乐；原版演出' : '',
      contentNote: i === 1 ? '保留双语封面及演奏说明' : '',
      imageDimensions: i === 1 ? '2160 × 3008 px' : '',
      sourceLimitations: i === 2 ? ['原视频仅含节选，缺少完整终曲。'] : [],
      sourceAnnotations: i === 3 ? ['演出采用重复段落。'] : [],
      aliases: i === 31 ? ['西部的歌'] : [],
    };
  }),
};
const render = data => execFileSync('python3', ['-c', 'import json,sys;sys.dont_write_bytecode=True;sys.path.insert(0,"scripts");import jiumeng_full_scores as j;print(j.render(json.load(sys.stdin)))'], {cwd: root, input: JSON.stringify(data), encoding: 'utf8', stdio: ['pipe', 'pipe', 'pipe'], maxBuffer: 4 * 1024 * 1024});
const html = render(fixture);
const tick = () => new Promise(resolve => setImmediate(resolve));
function surface(suffix = '') {
  const errors = [];
  const virtualConsole = new VirtualConsole();
  virtualConsole.on('jsdomError', error => errors.push(error.message));
  const dom = new JSDOM(html, {url: `https://taitai2025.github.io/scores/library/jiumeng/${suffix}`, runScripts: 'outside-only', virtualConsole});
  const w = dom.window;
  w.HTMLElement.prototype.scrollIntoView = function () {};
  w.eval(code);
  const q = selector => w.document.querySelector(selector);
  const all = selector => [...w.document.querySelectorAll(selector)];
  const type = (name, value) => { const field = q(`[name="${name}"]`); field.value = value; field.dispatchEvent(new w.Event('input', {bubbles: true})); };
  return {dom, w, q, all, type, errors, close() { assert.deepEqual(errors, []); dom.window.close(); }};
}

test('without JavaScript, the complete catalogue and all direct files remain available', () => {
  const dom = new JSDOM(html);
  assert.equal(dom.window.document.querySelectorAll('[data-score-id]').length, 55);
  assert.equal(dom.window.document.querySelectorAll('.jfs-download').length, 55);
  assert.match(dom.window.document.querySelector('#score-BV0000000002').textContent, /缺少完整终曲/);
  assert.match(dom.window.document.querySelector('#score-BV0000000003').textContent, /演出采用重复段落/);
  dom.window.close();
});

test('compact titles retain complete source, cover and measured image metadata in file information', () => {
  const dom = new JSDOM(html);
  const item = dom.window.document.querySelector('#score-BV0000000001');
  assert.equal(item.querySelector('h3').textContent, '测试曲目1');
  assert.match(item.querySelector('details').textContent, /原版演出/);
  assert.match(item.querySelector('details').textContent, /保留双语封面及演奏说明/);
  assert.match(item.querySelector('details').textContent, /2160 × 3008 px/);
  assert.equal(item.querySelector('.jfs-quality').textContent, '4K');
  dom.window.close();
});

test('pagination shows 24 files at a time and keeps all 55 reachable without duplication', () => {
  const s = surface();
  try {
    const seen = [];
    for (let page = 1; page <= 3; page++) {
      assert.match(s.q('#jfs-page-status').textContent, new RegExp(`第 ${page} / 3 页`));
      const rows = s.all('[data-score-id]');
      assert.equal(rows.length, page === 3 ? 7 : 24);
      seen.push(...rows.map(row => row.dataset.scoreId));
      if (page < 3) s.q('[data-jfs-next]').click();
    }
    assert.equal(new Set(seen).size, 55);
    assert.equal(s.q('[data-jfs-next]').disabled, true);
    assert.equal(new URL(s.w.location.href).searchParams.get('page'), '3');
    s.q('[data-jfs-prev]').click();
    assert.equal(s.w.document.activeElement.id, 'jfs-heading');
  } finally { s.close(); }
});

test('selecting a collection keeps actual source order and updates shareable URLs', () => {
  const s = surface();
  try {
    s.q('[data-collection="orchestra"]').click();
    assert.equal(s.q('#jfs-heading').textContent, '民族管弦乐合集');
    assert.equal(s.q('[data-score-id]').dataset.scoreId, 'BV0000000040');
    assert.equal(s.q('[name="collection"]').value, 'orchestra');
    assert.equal(new URL(s.w.location.href).searchParams.get('collection'), 'orchestra');
    assert.equal(s.q('[data-collection="orchestra"]').getAttribute('aria-current'), 'true');
    s.type('sort', 'pages');
    assert.equal(s.q('[data-score-id]').dataset.scoreId, 'BV0000000040');
  } finally { s.close(); }
});

test('search supports aliases, multiple words, original BV IDs and source notes', () => {
  const s = surface();
  try {
    s.type('q', '张朝 西部的歌');
    assert.equal(s.all('[data-score-id]').length, 1);
    assert.equal(s.q('[data-score-id]').dataset.scoreId, 'BV0000000031');
    s.type('q', 'BV0000000048');
    assert.equal(s.q('[data-score-id]').dataset.scoreId, 'BV0000000048');
    s.type('q', '终曲');
    assert.equal(s.q('[data-score-id]').dataset.scoreId, 'BV0000000002');
  } finally { s.close(); }
});

test('source-limited files and other annotated versions are distinguishable', () => {
  const s = surface();
  try {
    s.type('scope', 'limited');
    assert.deepEqual(s.all('[data-score-id]').map(n => n.dataset.scoreId), ['BV0000000002']);
    s.type('scope', 'annotated');
    assert.deepEqual(s.all('[data-score-id]').map(n => n.dataset.scoreId), ['BV0000000003']);
    s.type('resolution', '1080P');
    assert.equal(s.all('[data-score-id]').length, 0);
    assert.equal(s.q('#jfs-empty').hidden, false);
  } finally { s.close(); }
});

test('empty results can be cleared and focus returns to search', async () => {
  const s = surface();
  try {
    s.type('q', '不存在的作品');
    assert.equal(s.q('#jfs-empty').hidden, false);
    assert.equal(s.q('#jfs-pagination').hidden, true);
    s.q('[data-jfs-clear]').click();
    await tick();
    assert.equal(s.all('[data-score-id]').length, 24);
    assert.equal(s.q('[name="q"]').value, '');
    assert.equal(s.w.document.activeElement.id, 'jfs-query');
    assert.equal(s.w.location.search, '');
  } finally { s.close(); }
});

test('reload and history restore filters, and an exact record hash reveals its page', () => {
  const s = surface('?collection=orchestra&resolution=4K&page=99#score-BV0000000031');
  try {
    assert.equal(s.q('[name="collection"]').value, 'orchestra');
    assert.equal(s.q('[name="resolution"]').value, '4K');
    assert.ok(s.q('#score-BV0000000031'));
    assert.equal(s.all('[data-score-id]').length, 20);
    s.w.history.replaceState({}, '', '?page=3');
    s.w.dispatchEvent(new s.w.PopStateEvent('popstate'));
    assert.equal(s.q('[name="collection"]').value, '');
    assert.equal(s.all('[data-score-id]').length, 7);
    s.w.history.replaceState({}, '', '#score-BV0000000030');
    s.w.dispatchEvent(new s.w.HashChangeEvent('hashchange'));
    assert.ok(s.q('#score-BV0000000030'));
  } finally { s.close(); }
});

test('publication guard rejects private storage, unsigned protection claims, and duplicate files', () => {
  for (const mutate of [
    data => { data.passwordProtected = false; },
    data => { data.items[0].pdfUrl = 'https://drive.google.com/file/d/private-id/view'; },
    data => { data.items[0].pdfUrl += '?token=secret'; },
    data => { data.items[1].pdfUrl = data.items[0].pdfUrl; },
    data => { data.items[0].sourceUrl = data.items[1].sourceUrl; },
  ]) {
    const data = structuredClone(fixture);
    mutate(data);
    assert.throws(() => render(data));
  }
});
