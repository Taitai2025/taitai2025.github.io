import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {createRequire} from 'node:module';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
import {test} from 'node:test';

const root = process.env.SCORE_TEST_ROOT || fileURLToPath(new URL('../', import.meta.url));
const sourceRoot = process.env.SCORE_TEST_SOURCE_ROOT || root;
const deps = process.env.SCORE_TEST_DEPS;
const {JSDOM} = (deps ? createRequire(path.join(deps, 'package.json')) : createRequire(import.meta.url))('jsdom');
const source = readFileSync(path.join(sourceRoot, 'scores/search-han.js'), 'utf8') + '\n'
  + readFileSync(path.join(sourceRoot, 'scores/filters.js'), 'utf8');
const page = (slug) => readFileSync(path.join(root, 'scores/work', slug, 'index.html'), 'utf8');
const escape = value => value.replace(/[&"<>]/g, char => ({'&':'&amp;', '"':'&quot;', '<':'&lt;', '>':'&gt;'}[char]));
function fixture(html, query = '') {
  const dom = new JSDOM(html, {url: 'https://taitai2025.github.io/scores/work/test/' +
    (query ? '?q='+encodeURIComponent(query) : ''), runScripts: 'outside-only'});
  dom.window.eval(source);
  const doc = dom.window.document;
  const input = doc.querySelector('[data-filters] input[type=search]');
  return {doc, dom, files(query) {
    if (query !== undefined) { input.value = query; input.dispatchEvent(new dom.window.Event('input', {bubbles:true})); }
    return [...doc.querySelectorAll('[data-entry]:not([hidden]) [data-filename]:not([hidden])')].map(x => x.dataset.filename);
  }, close() { dom.window.close(); }};
}
function synthetic(rows) {
  return '<form data-filters><input type="search"><p data-filter-status role="status"></p></form>'
    + '<details data-entry data-search="二胡1 二胡Ⅰ"><summary>二胡1 <span data-voice-count></span></summary>'
    + rows.map(row => `<p data-filename="${escape(row.name)}" data-melody="${row.melody || 'with'}"`
      + (row.alias ? ` data-part-section="${escape(row.alias)}"` : '')
      + (row.scope ? ` data-part-scope="${escape(row.scope)}"` : '')
      + `><a href="/retained/${encodeURIComponent(row.name)}">${escape(row.name)}</a></p>`).join('')
    + '</details><p data-filter-empty hidden>没有匹配文件</p>';
}

test('explicit ordinal spellings match whole units and never 1 as a prefix of 10 or 11', () => {
  const rows = [1, 10, 11, 20, 21, 101].map(n => ({name:`第${n}乐章_二胡1_首调.pdf`}));
  const f = fixture(synthetic(rows));
  try {
    const groups = [[1,['第1乐章','第一乐章','第 １ 乐 章','第　一　樂　章','第Ⅰ乐章','第01乐章']],
      [10,['第10乐章','第十乐章','第一十乐章','第 １0 乐章','第Ⅹ乐章','第一〇乐章']],
      [11,['第11乐章','第十一乐章','第Ⅺ乐章']], [20,['第二十乐章']],
      [21,['第二十一乐章']], [101,['第一百零一乐章']]];
    for (const [n, values] of groups) for (const value of values) {
      assert.deepEqual(f.files(value), [`第${n}乐章_二胡1_首调.pdf`], value);
    }
    assert.deepEqual(f.files('第1曲'), []);
    assert.deepEqual(f.files('第1段'), []);
    assert.deepEqual(f.files('第一乐章 第十乐章'), []);
  } finally { f.close(); }
});

test('ordinals compose with joined voice, format and melody terms and preserve links', () => {
  const rows = [1,10].flatMap(n => ['带主旋律','不带主旋律'].map(label => ({
    name:`目录${n}_二胡1_首调_${label}.pdf`, alias:`第${n}乐章`, melody:label==='带主旋律'?'with':'without'})));
  const html = synthetic(rows), f=fixture(html);
  try {
    const original = [...f.doc.querySelectorAll('[data-filename]')].map(x => [x.dataset.filename, x.textContent, x.querySelector('a').getAttribute('href')]);
    assert.deepEqual(f.files('二胡Ⅰ第一乐章首调不带主旋律'), [rows[1].name]);
    assert.deepEqual(f.files('二胡 １ 第 十 乐 章 首调 带主旋律'), [rows[2].name]);
    assert.deepEqual(f.files('二胡2 第一乐章'), []);
    assert.deepEqual(f.files(''), rows.map(x=>x.name));
    assert.deepEqual([...f.doc.querySelectorAll('[data-filename]')].map(x => [x.dataset.filename, x.textContent, x.querySelector('a').getAttribute('href')]), original);
  } finally {f.close();}
});

test('no aliases are invented from serials, voice numbers, dates, versions or bar ranges', () => {
  const names = ['0001_二胡1_首调.pdf', '2026-01-10_v1_二胡1.pdf', '第1—10小节_二胡1.pdf', '第一版_二胡1.pdf', '引子_二胡1.pdf'];
  const f=fixture(synthetic(names.map(name=>({name}))));
  try {
    for (const query of ['第1乐章','第一曲','第1段','第十乐章']) assert.deepEqual(f.files(query), [], query);
    assert.deepEqual(f.files('引子'), [names[4]]);
    assert.deepEqual(f.files(names[0]), [names[0]]);
  } finally {f.close();}
});

test('existing explicit rehearsal scope stays a section, never a movement', () => {
  const f=fixture(synthetic([{name:'01_P01_梆笛.pdf',scope:'第1段·晨光'}, {name:'10_P01_梆笛.pdf',scope:'第10段·夜曲'}, {name:'00_P01_梆笛.pdf',scope:'整曲'}]));
  try {
    assert.deepEqual(f.files('第 一 段'), ['01_P01_梆笛.pdf']);
    assert.deepEqual(f.files('第Ⅹ段'), ['10_P01_梆笛.pdf']);
    assert.deepEqual(f.files('第一乐章'), []);
    assert.deepEqual(f.files('晨光'), ['01_P01_梆笛.pdf']);
    assert.deepEqual(f.files('整曲'), ['00_P01_梆笛.pdf']);
  } finally {f.close();}
});

test('Qicai chapter numbers find the exact named sections without including the complete score', () => {
  const f=fixture(page('qicai-zhihe'));
  try {
    for (const [n,name] of ['绿 风之歌','蓝 水之歌','黄 山之歌','青 月亮歌','赤 火之歌','紫 天之歌','橙 太阳歌'].entries()) {
      const named=f.files(name); assert.equal(named.length,132);
      assert.deepEqual(f.files(`第${n+1}乐章`),named);
      assert.ok(named.every(filename=>!filename.includes('全曲')));
    }
    assert.deepEqual(f.files('第一乐章'),f.files('绿 风之歌'));
    assert.deepEqual(f.files('高音笙第 １ 乐章首调不带主旋律'), f.files('高音笙 绿 风之歌 首调 不带主旋律'));
    assert.deepEqual(f.files('第1曲'),[]);
    assert.deepEqual(f.files('第10乐章'),[]);
    const originalName = f.doc.querySelector('[data-filename]').dataset.filename;
    assert.deepEqual(f.files(originalName), [originalName]);
    assert.equal(f.files('').length,1056);
  } finally {f.close();}
});

test('Hongloumeng uses numbered pieces, preserving named lookup and 1/10/11 boundaries', () => {
  const f=fixture(page('hongloumeng-zuqu'));
  try {
    for (const [n,name] of [[1,'序曲'],[10,'叹香菱'],[11,'聪明累'],[15,'葬花吟']]) {
      const named=f.files(name); assert.ok(named.length>0);
      assert.deepEqual(f.files(`第${n}曲`),named);
    }
    assert.deepEqual(f.files('第 一 分 曲'),f.files('序曲'));
    assert.deepEqual(f.files('第十曲'),f.files('叹香菱'));
    assert.deepEqual(f.files('第 １１ 曲'),f.files('聪明累'));
    assert.deepEqual(f.files('第1乐章'),[]);
    assert.equal(f.files('').length,1380);
  } finally {f.close();}
});

test('established explicitly numbered suites remain searchable across Chinese and Arabic spellings', () => {
  for (const [slug,name] of [['taiyang-song','踏江'],['xibei-suite','老天爷下甘雨'],
    ['caoyuan-yingxiong-xiaojiemei','草原放牧'],['spring-suite','杜鹃花开'],['zai-na-yao-yuan-de-di-fang','马车夫舞曲']]) {
    const f=fixture(page(slug));
    try {
      const named=f.files(name);assert.ok(named.length>0,slug);
      for (const query of ['第1乐章','第一乐章','第 １ 乐 章','第Ⅰ乐章']) assert.deepEqual(f.files(query),named,slug+' '+query);
      assert.deepEqual(f.files('第10乐章'),[],slug);
    } finally {f.close();}
  }
});

test('ordinal deep links preserve user spelling; clear restores rows and hides the empty state', () => {
  const f=fixture(page('qicai-zhihe'),'第 １ 乐章');
  try {
    assert.equal(f.files().length,132);
    assert.equal(new URL(f.dom.window.location.href).searchParams.get('q'),'第 １ 乐章');
    assert.equal(f.files('第十乐章').length,0);
    assert.equal(f.doc.querySelector('[data-filter-empty]').hidden,false);
    assert.equal(f.files('').length,1056);
    assert.equal(f.doc.querySelector('[data-filter-empty]').hidden,true);
    assert.equal(new URL(f.dom.window.location.href).searchParams.has('q'),false);
  } finally {f.close();}
});
