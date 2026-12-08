// Run after the score-site build. Exercises real rendered pages and browser storage.
import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
import {createRequire} from 'node:module';
const require = createRequire(import.meta.url);
const {JSDOM, VirtualConsole} = require('jsdom');
const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const assetRoot = process.env.GUOYUE_TEST_ASSET_ROOT || root;
const catalogue = JSON.parse(fs.readFileSync(path.join(root, 'scores/collection-index.json'), 'utf8'));
const code = fs.readFileSync(path.join(root, 'scores/experience.js'), 'utf8');
const KEY = 'guoyue.programme.v1';
const slugs = ['dream-space', 'triumphal-march', 'summer-holiday'];
const ids = slugs.map(slug => 'licensed:' + slug);
const selected = catalogue.records.filter(record => ids.includes(record.id));
const tick = () => new Promise(resolve => setImmediate(resolve));
async function page(route, initial = null, omitted = []) {
  const errors = [], downloads = [], console = new VirtualConsole();
  console.on('jsdomError', error => errors.push(error.message));
  const dom = new JSDOM(fs.readFileSync(path.join(root, route, 'index.html'), 'utf8'), {
    url: 'https://taitai2025.github.io/' + route + '/', runScripts: 'outside-only', virtualConsole: console,
  });
  const w = dom.window;
  w.fetch = async () => ({ok: true, json: async () => ({...catalogue, records: catalogue.records.filter(r => !omitted.includes(r.id))})});
  w.Blob = globalThis.Blob;
  w.URL.createObjectURL = blob => { downloads.push(blob); return 'blob:licensed-check'; };
  w.URL.revokeObjectURL = () => {};
  w.HTMLAnchorElement.prototype.click = function () {};
  w.HTMLDialogElement.prototype.showModal = function () { this.setAttribute('open', ''); };
  w.HTMLDialogElement.prototype.close = function () { this.removeAttribute('open'); };
  if (initial) w.localStorage.setItem(KEY, JSON.stringify(initial));
  w.eval(code); await tick();
  return {w, doc: w.document, downloads, errors, saved: () => JSON.parse(w.localStorage.getItem(KEY)), close: () => dom.window.close()};
}
const results = [];
async function check(name, run) {
  try { await run(); results.push({name, passed: true}); }
  catch (error) { results.push({name, passed: false, error: error.stack}); }
}
await check('licensed metadata retains exact source, format, licence and existing downloads', () => {
  assert.equal(selected.length, 3);
  for (const record of selected) {
    const directory = path.join(assetRoot, record.url);
    const edition = JSON.parse(fs.readFileSync(path.join(directory, 'edition.json'), 'utf8'));
    assert.equal(record.kind, '非商业授权简谱');
    assert.equal(record.license.url, edition.license);
    assert.deepEqual(record.sourceLinks.map(link => link.url), [edition.source_page, edition.original_score]);
    assert.ok(record.format && record.version && record.variants.length);
    assert.deepEqual(record.movements, []);
    assert.equal(record.downloads.length, 2);
    for (const download of record.downloads) assert.ok(fs.existsSync(path.join(assetRoot, download.url)), download.url);
  }
  assert.deepEqual(selected.find(r => r.slug === 'dream-space').instruments, ['大笛', '中胡', '大提琴', '低音提琴']);
  for (const record of selected.filter(r => r.slug !== 'dream-space')) {
    assert.deepEqual(record.instruments, []);
    assert.deepEqual(record.instrumentLinks, {});
    assert.doesNotMatch(record.fileSummary, /独立分谱/);
  }
});
for (const route of ['scores/search', 'scores/arrangements/licensed', ...slugs.map(slug => 'scores/arrangements/licensed/' + slug)]) {
  await check('real add buttons persist and reload on ' + route, async () => {
    const s = await page(route);
    let saved;
    try {
      const buttons = [...s.doc.querySelectorAll('[data-collect]')].filter(button => ids.includes(button.dataset.collect));
      const expected = slugs.some(slug => route.endsWith('/' + slug)) ? 1 : 3;
      assert.equal(buttons.length, expected);
      for (const button of buttons) { button.click(); assert.equal(button.getAttribute('aria-pressed'), 'true'); }
      saved = s.saved();
      assert.deepEqual(saved.items.map(item => item.id).sort(), buttons.map(button => button.dataset.collect).sort());
      assert.deepEqual(s.errors, []);
    } finally { s.close(); }
    const reopened = await page(route, saved);
    try {
      for (const item of saved.items) assert.equal(reopened.doc.querySelector(`[data-collect="${item.id}"]`).getAttribute('aria-pressed'), 'true');
      assert.deepEqual(reopened.saved(), saved);
    } finally { reopened.close(); }
  });
}
const plan = {schemaVersion: 1, title: '授权曲目试排', date: '', notes: '', items: ids.map(id => ({id, minutes: '', note: ''}))};
await check('planner preserves source links, downloads, licence, variants and portable exports', async () => {
  const s = await page('scores/planner', plan);
  try {
    for (const record of selected) {
      const row = s.doc.querySelector(`[data-plan-id="${record.id}"]`);
      assert.ok(row.textContent.includes(record.version));
      assert.ok(row.textContent.includes(record.access));
      const actual = [...row.querySelectorAll('.plan-sources a')].map(a => a.getAttribute('href'));
      assert.deepEqual(actual, [...record.sourceLinks, record.license, ...record.downloads].map(link => link.url));
      row.querySelector('.plan-select input').click();
    }
    s.doc.querySelector('#compare-plan').click();
    for (const record of selected) {
      assert.ok(s.doc.querySelector('#comparison-content').textContent.includes(record.fileSummary));
      for (const variant of record.variants) assert.ok(s.doc.querySelector('#comparison-content').textContent.includes(variant));
    }
    s.doc.querySelector('#export-plan').click();
    assert.deepEqual(JSON.parse(await s.downloads.at(-1).text()), plan);
    s.doc.querySelector('#export-plan-csv').click();
    const csv = await s.downloads.at(-1).text();
    for (const record of selected) {
      assert.ok(csv.includes(record.license.url));
      assert.ok(csv.includes(record.version));
      for (const link of [...record.sourceLinks, ...record.downloads]) assert.ok(csv.includes(link.url));
    }
    assert.deepEqual(s.errors, []);
  } finally { s.close(); }
});
await check('a temporarily absent licensed edition remains in local backups and imports', async () => {
  const s = await page('scores/planner', plan, [ids[0]]);
  try {
    assert.ok(s.doc.querySelector(`[data-plan-id="${ids[0]}"]`).textContent.includes('目录暂不可用'));
    s.doc.querySelector('#plan-title').dispatchEvent(new s.w.Event('input', {bubbles: true}));
    assert.deepEqual(s.saved().items, plan.items);
    s.doc.querySelector('#export-plan').click();
    assert.deepEqual(JSON.parse(await s.downloads.at(-1).text()).items, plan.items);
    const input = s.doc.querySelector('#plan-file'), content = JSON.stringify(plan);
    Object.defineProperty(input, 'files', {value: [{size: Buffer.byteLength(content), text: async () => content}]});
    input.dispatchEvent(new s.w.Event('change', {bubbles: true})); await tick();
    assert.ok(s.doc.querySelector('.import-preview[open]'));
    [...s.doc.querySelectorAll('.import-preview button')].find(b => b.textContent === '替换当前清单').click();
    assert.deepEqual(s.saved().items, plan.items);
  } finally { s.close(); }
});
await check('instrument entries target only four delivered quartet parts and real PDF links', () => {
  const dom = new JSDOM(fs.readFileSync(path.join(root, 'scores/instruments/index.html'), 'utf8'));
  const quartet = new JSDOM(fs.readFileSync(path.join(root, 'scores/arrangements/licensed/dream-space/index.html'), 'utf8'));
  try {
    const links = [...dom.window.document.querySelectorAll('a')].filter(a => a.getAttribute('href')?.startsWith('/scores/arrangements/licensed/'));
    assert.equal(links.length, 4);
    assert.deepEqual(links.map(a => a.closest('article').querySelector('h3').textContent), ['大笛', '中胡', '大提琴', '低音提琴']);
    for (const link of links) {
      const url = new URL(link.getAttribute('href'), 'https://taitai2025.github.io');
      assert.equal(url.pathname, '/scores/arrangements/licensed/dream-space/');
      const card = quartet.window.document.getElementById(url.hash.slice(1));
      assert.ok(card);
      const parts = [...card.querySelectorAll('a')]; assert.equal(parts.length, 4);
      for (const part of parts) assert.ok(fs.existsSync(path.join(assetRoot, part.getAttribute('href'))));
    }
  } finally { dom.window.close(); quartet.window.close(); }
});
for (const result of results) console.log(`${result.passed ? 'PASS' : 'FAIL'} ${result.name}${result.error ? '\n' + result.error : ''}`);
console.log(`${results.filter(r => r.passed).length}/${results.length} licensed planner checks passed.`);
if (results.some(r => !r.passed)) process.exitCode = 1;
