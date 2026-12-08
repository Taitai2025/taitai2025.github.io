import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { createRequire } from 'node:module';
import { test } from 'node:test';

const { JSDOM } = createRequire(import.meta.url)('jsdom');
const source = readFileSync(new URL('../scores/filters.js', import.meta.url), 'utf8');

function fixture(html) {
  const dom = new JSDOM(html, {url: 'https://taitai2025.github.io/scores/work/taiyang-song/',
    runScripts: 'outside-only'});
  const { document, Event } = dom.window;
  dom.window.eval(source);
  const input = document.querySelector('input[type="search"]');
  return {
    files(query) {
      input.value = query;
      input.dispatchEvent(new Event('input', {bubbles: true}));
      return [...document.querySelectorAll('[data-entry]:not([hidden]) [data-filename]:not([hidden])')]
        .map(node => node.dataset.filename);
    },
    close: () => dom.window.close(),
  };
}

test('the full name of an actual movement and a numbered voice both find exact files', () => {
  const html = readFileSync(new URL('../scores/work/taiyang-song/index.html', import.meta.url), 'utf8');
  const page = fixture(html);
  try {
    const reference = page.files('踏江');
    assert.ok(reference.length > 0);
    for (const query of ['第1乐章', '第１乐章', '第Ⅰ乐章']) {
      assert.deepEqual(page.files(query), reference);
    }
    const split = page.files('梆笛 第1乐章 带主旋律');
    assert.equal(split.length, 2);
    assert.ok(split.every(name => name.includes('梆笛') && name.includes('带主旋律')));
  } finally {
    page.close();
  }
});

test('a numbered voice query does not read the first digit of a longer voice number', () => {
  const page = fixture('<form data-filters><input type="search" /><p data-filter-status></p></form>'
    + ['二胡1', '二胡2', '二胡11'].map(name =>
      `<details data-entry data-search="${name}"><summary data-voice-count></summary>
       <p data-filename="第1乐章_${name}_固定调.pdf"></p></details>`).join(''));
  try {
    for (const query of ['二胡1', '二胡Ⅰ', '二胡 １ 第Ⅰ乐章']) {
      assert.deepEqual(page.files(query), ['第1乐章_二胡1_固定调.pdf']);
    }
    assert.deepEqual(page.files('二胡11'), ['第1乐章_二胡11_固定调.pdf']);
  } finally {
    page.close();
  }
});

test('established instrument aliases find the original voice PDFs', () => {
  const html = readFileSync(new URL('../scores/work/qin-bingmayong/index.html', import.meta.url), 'utf8');
  const page = fixture(html);
  try {
    for (const [alias, name] of [['大三弦', '三弦'], ['大革胡', '革胡']]) {
      const found = page.files(alias);
      assert.ok(found.length > 0);
      assert.ok(found.every(filename => filename.includes(name)));
    }
  } finally {
    page.close();
  }
});


test('joined voice and version queries match the correct files and clearing restores every section', () => {
  const html = readFileSync(new URL('../scores/work/hongloumeng-zuqu/index.html', import.meta.url), 'utf8');
  const page = fixture(html);
  try {
    const all = page.files('');
    const lead = page.files('中音笙 首调 带主旋律');
    const plain = page.files('中音笙 首调 不带主旋律');
    assert.ok(lead.length && plain.length);
    assert.ok(lead.every(name => !plain.includes(name)));
    assert.deepEqual(page.files('中音笙首调带主旋律'), lead);
    assert.deepEqual(page.files('中音笙首调不带主旋律'), plain);
    assert.deepEqual(page.files('不存在的分谱测试'), []);
    assert.deepEqual(page.files('中音笙首调无主旋律'), plain);
    assert.deepEqual(page.files(''), all);
  } finally {
    page.close();
  }
});


test('the suggested voice and format describe existing parts in the current work', () => {
  for (const slug of ['hongloumeng-zuqu', 'taiyang-song', 'qin-bingmayong', 'chama-xuanduan']) {
    const html = readFileSync(new URL(`../scores/work/${slug}/index.html`, import.meta.url), 'utf8');
    const shown = html.match(/<label class="field">筛选文件<input [^>]*placeholder="如 ([^"]+)"/u);
    assert.ok(shown, slug);
    const page = fixture(html);
    try { assert.ok(page.files(shown[1]).length > 0, `${slug}: ${shown[1]}`); }
    finally { page.close(); }
  }
});
