import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { createRequire } from 'node:module';
import { test } from 'node:test';

const { JSDOM } = createRequire(import.meta.url)('jsdom');
const source = readFileSync(new URL('../scores/search-han.js', import.meta.url), 'utf8') + '\n'
  + readFileSync(new URL('../scores/filters.js', import.meta.url), 'utf8');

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

test('explicit section labels find numerically named files while preserving download filenames', () => {
  const scopes = [['00', '整曲'], ['01', '第1段·晨光'], ['02', '第2段·战争'],
    ['03', '第3段·哭泣'], ['04', '第4段·葬礼'], ['05', '第5段·为理想而战'], ['06', '第6段·未来的希望']];
  const names = scopes.flatMap(([code, scope]) => ['带主旋律', '不带主旋律'].map(melody => ({
    filename: `${code}_P01_梆笛_固定调_${melody}.pdf`, scope,
    melody: melody === '带主旋律' ? 'with' : 'without',
  })));
  const page = fixture('<form data-filters><input type="search" /><p data-filter-status></p></form>'
    + '<details data-entry data-search="梆笛"><summary>梆笛 <small data-voice-count></small></summary>'
    + names.map(row => `<p data-filename="${row.filename}" data-part-scope="${row.scope}" data-melody="${row.melody}"></p>`).join('')
    + '</details>');
  try {
    assert.equal(page.files('').length, 14);
    for (const [code, scope] of scopes) {
      const name = scope.split('·').at(-1);
      assert.deepEqual(page.files(`梆笛 ${name} 固定调 带主旋律`), [`${code}_P01_梆笛_固定调_带主旋律.pdf`]);
    }
    assert.deepEqual(page.files('第Ⅲ段 不带主旋律'), ['03_P01_梆笛_固定调_不带主旋律.pdf']);
    assert.deepEqual(page.files('整曲 哭泣'), []);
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


test('copied titles with Chinese or ASCII quote marks match their unquoted library results', () => {
  for (const slug of ['library', 'search']) {
    const html = readFileSync(new URL(`../scores/${slug}/index.html`, import.meta.url), 'utf8');
    const dom = new JSDOM(html, {url: `https://taitai2025.github.io/scores/${slug}/`, runScripts: 'outside-only'});
    try {
      dom.window.eval(source);
      const input = dom.window.document.querySelector('input[type="search"]');
      const search = (query) => {
        input.value = query;
        input.dispatchEvent(new dom.window.Event('input', {bubbles: true}));
        return [...dom.window.document.querySelectorAll('[data-entry]:not([hidden]) h3')].map(node => node.textContent);
      };
      const reference = search('太阳颂');
      assert.ok(reference.length);
      for (const query of ['《太阳颂》', '“太阳颂”', '「太阳颂」', '『太阳颂』', '‘太阳颂’', '"太阳颂"', "'太阳颂'"]) {
        assert.deepEqual(search(query), reference, `${slug}: ${query}`);
      }
      assert.deepEqual(search('秦·兵马俑'), search('秦兵马俑'));
      assert.deepEqual(search('不存在测试曲'), []);
      assert.equal(search('').length, dom.window.document.querySelectorAll('[data-entry]').length);
    } finally { dom.window.close(); }
  }
});

test('all numbered members find the original Hongloumeng combined files without inventing a third voice', () => {
  const page = fixture(readFileSync(new URL('../scores/work/hongloumeng-zuqu/index.html', import.meta.url), 'utf8'));
  try {
    for (const voice of ['唢呐', '古筝']) {
      const first = page.files(`${voice}1`);
      assert.equal(first.length, 8);
      for (const number of ['2', 'II', 'Ⅱ', '２']) assert.deepEqual(page.files(`${voice}${number}`), first);
      assert.deepEqual(page.files(`${voice}3`), []);
    }
    const second = page.files('二胡2');
    assert.equal(second.length, 60);
    assert.equal(second.filter(name => name.startsWith('二胡1、2_')).length, 8);
    assert.ok(second.every(name => !/^二胡(?:1|Ⅰ|I| I)_/u.test(name)));
  } finally { page.close(); }
});

test('actual combined lists, underscore labels and short voice ranges are reachable from every member', () => {
  const examples = [
    ['qiaoran', '柳琴', [1, 2]], ['qiaoran', '琵琶', [1, 2]],
    ['chiweiduiyuan-wucundaowu', 'Bb调小号', [1, 2, 3]],
    ['guhuai-xungen', '中音笙', [1, 2]],
    ['xibei-suite', '竹笛', [1, 2]],
  ];
  for (const [slug, voice, numbers] of examples) {
    const page = fixture(readFileSync(new URL(`../scores/work/${slug}/index.html`, import.meta.url), 'utf8'));
    try {
      const first = page.files(`${voice}${numbers[0]}`);
      assert.ok(first.length, `${slug}: ${voice}`);
      for (const number of numbers) assert.deepEqual(page.files(`${voice}${number}`), first, `${slug}: ${voice}${number}`);
      assert.deepEqual(page.files(`${voice}${numbers.at(-1) + 1}`), []);
    } finally { page.close(); }
  }
});

test('number aliases distinguish enumerated members, bounded ranges, unrelated voices and movement metadata', () => {
  const names = ['二胡1、3', '柳琴1-3', '琵琶1-999', '古筝1、扬琴2', '二胡11', '中胡'];
  const page = fixture('<form data-filters><input type="search" /><p data-filter-status></p></form>'
    + names.map(name => `<details data-entry data-search="${name}${name === '中胡' ? ' 假标签1、2' : ''}"><summary>${name} <small data-voice-count></small></summary><p data-filename="第1-3乐章_${name}_固定调.pdf"></p></details>`).join(''));
  try {
    assert.equal(page.files('二胡1').length, 1);
    assert.deepEqual(page.files('二胡2'), []);
    assert.deepEqual(page.files('二胡3'), ['第1-3乐章_二胡1、3_固定调.pdf']);
    assert.deepEqual(page.files('二胡11'), ['第1-3乐章_二胡11_固定调.pdf']);
    assert.deepEqual(page.files('柳琴2'), ['第1-3乐章_柳琴1-3_固定调.pdf']);
    assert.deepEqual(page.files('琵琶2'), []);
    assert.deepEqual(page.files('古筝2'), []);
    assert.deepEqual(page.files('扬琴1'), []);
    assert.deepEqual(page.files('第2乐章'), []);
    assert.deepEqual(page.files('假标签2'), []);
  } finally { page.close(); }
});
