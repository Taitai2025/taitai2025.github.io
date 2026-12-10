import assert from 'node:assert/strict';
import {existsSync, readFileSync, readdirSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {createRequire} from 'node:module';
import {dirname, join, resolve} from 'node:path';
import {fileURLToPath} from 'node:url';
import {test} from 'node:test';
const {JSDOM} = createRequire(import.meta.url)('jsdom');
const root = process.env.SCORE_TEST_ROOT || resolve(dirname(fileURLToPath(import.meta.url)), '..');
const read = path => readFileSync(join(root, path), 'utf8');
const han = existsSync(join(root, 'scores/search-han.js')) ? read('scores/search-han.js') : '';
const selectors = {
  '/scores/library/': '[data-entry]',
  '/scores/events/programmes/': '[data-entry]',
  '/scores/repertoire-index/': '[data-repertoire-card]',
  '/scores/sources/jiumeng-quq/': '[data-video-id]',
};
function open(route, {query = '', fold = true, fixture = null} = {}) {
  const dom = new JSDOM(read(route.slice(1) + 'index.html'), {
    url: 'https://taitai2025.github.io' + route + (query ? '?' + new URLSearchParams({q: query}) : ''),
    runScripts: 'outside-only',
  });
  const w = dom.window;
  if (fixture) fixture(w);
  if (fold && han) w.eval(han);
  const script = route === '/scores/events/' ? 'scores/events/calendar.js'
    : route === '/scores/repertoire-index/' ? 'scores/repertoire-index/repertoire.js'
    : route === '/scores/sources/jiumeng-quq/' ? 'scores/sources/jiumeng-quq/catalog.js' : 'scores/filters.js';
  w.eval(read(script));
  const input = w.document.querySelector('input[type="search"]');
  const selector = selectors[route] || '[data-event]';
  return {
    w, input,
    search(q) {
      input.value = q; input.dispatchEvent(new w.Event('input', {bubbles: true}));
      return [...w.document.querySelectorAll(selector)].filter(e => !e.hidden)
        .map(e => e.id || e.dataset.event || e.getAttribute('data-search'));
    },
    files(q) {
      input.value = q; input.dispatchEvent(new w.Event('input', {bubbles: true}));
      return [...w.document.querySelectorAll('[data-entry]:not([hidden]) [data-filename]:not([hidden])')]
        .map(e => e.dataset.filename);
    },
    close() { w.close(); },
  };
}
const groups = {
  '/scores/library/': [
    ['太阳颂', '太陽頌', '太陽颂', '《太陽颂》'],
    ['红楼梦组曲', '紅樓夢組曲', '红樓梦组曲'],
    ['春节序曲', '春節序曲', '春節序曲'],
  ],
  '/scores/events/programmes/': [
    ['國樂尋音', '国乐寻音', '國乐尋音'],
    ['樂韻飛揚', '乐韵飞扬', '樂韵飛扬'],
  ],
  '/scores/sources/jiumeng-quq/': [
    ['太阳颂', '太陽頌', '太陽颂'],
    ['绿野 顾冠仁', '綠野 顧冠仁', '绿野 顧冠仁'],
  ],
  '/scores/repertoire-index/': [
    ['红楼梦', '紅樓夢', '红樓梦'],
    ['春节序曲', '春節序曲', '春節序曲'],
    ['太阳颂', '太陽頌', '太陽颂'],
  ],
};
test('pinned official source is byte-verified and the generated fold is idempotent', () => {
  assert.ok(han, 'the shared fold has been built');
  const source = readFileSync(join(root, 'scores/vendor/opencc/TSCharacters.txt'));
  assert.equal(createHash('sha256').update(source).digest('hex'), '737c21c66f55a419dd6956cb3089476cdefc5a36877452631617696df1e5d925');
  assert.equal(createHash('sha256').update(readFileSync(join(root, 'scores/vendor/opencc/LICENSE'))).digest('hex'), 'b534e465949558eec2597b04f5092b5e161236a68dfbfd04d547592ac3964308');
  const window = new JSDOM('', {runScripts: 'outside-only'}).window;
  try {
    window.eval(han);
    const fold = window.GuoYueSearchFold;
    const defaults = new Map(source.toString().split(/\r?\n/).filter(l => l && !l.startsWith('#')).map(l => {
      const [key, values] = l.split('\t'); return [key, values.split(' ')[0]];
    }));
    for (const key of defaults.keys()) {
      let expected = key; const seen = new Set();
      while (defaults.has(expected) && defaults.get(expected) !== expected) {
        assert.ok(!seen.has(expected)); seen.add(expected); expected = defaults.get(expected);
      }
      assert.equal(fold(key), expected, key);
      assert.equal(fold(fold(key)), fold(key), key);
    }
    assert.equal(fold('Bb調小號Ⅱ / 二胡11-12_01.pdf'), 'Bb调小号Ⅱ / 二胡11-12_01.pdf');
    assert.equal(fold('ＡＢＣ １ⅠⅡ—、|🎵'), 'ＡＢＣ １ⅠⅡ—、|🎵');
    assert.equal(fold('薴苧苎'), '苎苎苎');
    assert.equal(fold('音樂與國樂'), '音乐与国乐');
  } finally { window.close(); }
});
for (const [route, cases] of Object.entries(groups)) {
  test(route + ': simplified, traditional and mixed queries find the same original records', () => {
    const page = open(route);
    try {
      const doc = page.w.document;
      const textBefore = [...doc.querySelectorAll(selectors[route])].map(e => e.textContent);
      const dataBefore = [...doc.querySelectorAll(selectors[route])].map(e => e.getAttribute('data-search'));
      const linksBefore = [...doc.querySelectorAll('main a[href]')].map(e => e.getAttribute('href'));
      const all = page.search('');
      for (const [reference, ...queries] of cases) {
        const ids = page.search(reference); assert.ok(ids.length > 0, reference);
        for (const q of queries) assert.deepEqual(page.search(q), ids, q);
      }
      assert.equal(page.search('不存在的演出曲目測試987654').length, 0);
      assert.equal(doc.querySelector('[data-filter-empty],[data-repertoire-empty],#jm-empty').hidden, false);
      assert.deepEqual(page.search(''), all);
      assert.deepEqual([...doc.querySelectorAll(selectors[route])].map(e => e.textContent), textBefore);
      assert.deepEqual([...doc.querySelectorAll(selectors[route])].map(e => e.getAttribute('data-search')), dataBefore);
      assert.deepEqual([...doc.querySelectorAll('main a[href]')].map(e => e.getAttribute('href')), linksBefore);
    } finally { page.close(); }
  });
  test(route + ': a mixed-form deep link restores its original query without rewriting the URL', () => {
    const query = cases[0][2], page = open(route, {query});
    try {
      assert.equal(page.input.value, query);
      const initial = [...page.w.document.querySelectorAll(selectors[route])].filter(e => !e.hidden).length;
      assert.ok(initial > 0);
      assert.equal(new URL(page.w.location.href).searchParams.get('q'), query);
      assert.equal(page.search(cases[0][0]).length, initial);
    } finally { page.close(); }
  });
}
test('calendar: mixed-form lookup composes with city and clearing against a fixed future fixture', () => {
  const page = open('/scores/events/', {fixture(w) {
    const template = w.document.querySelector('[data-event]');
    const events = [
      ['han-find', '國樂尋音', '台北', '2035-01-30T19:30+08:00'],
      ['han-fly', '樂韻飛揚', '台北', '2035-01-09T19:30+08:00'],
    ];
    const cards = events.map(([id, title, city, start]) => {
      const e = template.cloneNode(true);
      Object.assign(e.dataset, {event: id, starts: JSON.stringify([start]), city, search: title + ' ' + city,
        review: 'source-verified', verified: '2035-01-01'});
      e.querySelector('h2,h3').textContent = title;
      e.querySelectorAll('time').forEach(t => { t.dateTime = start; });
      return e;
    });
    w.document.querySelector('#event-list').replaceChildren(...cards);
    const RealDate = w.Date;
    w.Date = class extends RealDate {
      constructor(...args) { super(...(args.length ? args : ['2035-01-01T00:00:00+08:00'])); }
      static now() { return RealDate.parse('2035-01-01T00:00:00+08:00'); }
    };
  }});
  try {
    const original = page.w.document.querySelector('#event-list').textContent;
    for (const qs of [['國樂尋音','国乐寻音','國乐尋音'],['樂韻飛揚','乐韵飞扬','樂韵飛扬']]) {
      const reference = page.search(qs[0]); assert.equal(reference.length, 1);
      for (const q of qs.slice(1)) assert.deepEqual(page.search(q), reference);
    }
    const city = page.w.document.querySelector('#event-filters').elements.namedItem('city');
    city.value = '北京'; city.dispatchEvent(new page.w.Event('change', {bubbles: true}));
    assert.equal(page.w.document.querySelectorAll('[data-event]:not([hidden])').length, 0);
    city.value = ''; city.dispatchEvent(new page.w.Event('change', {bubbles: true}));
    assert.equal(page.search('').length, 2);
    assert.equal(page.w.document.querySelector('#event-list').textContent, original);
  } finally { page.close(); }
});
test('file lookup folds format words before splitting but preserves melody variants and combined voice numbers', () => {
  const page = open('/scores/work/hongloumeng-zuqu/');
  try {
    const metadata = () => [...page.w.document.querySelectorAll('[data-filename]')].map(e => ({
      name:e.dataset.filename, melody:e.dataset.melody, scope:e.dataset.partScope,
      links:[...e.querySelectorAll('a[href]')].map(a=>a.getAttribute('href')),
    }));
    const dataBefore = metadata(), all = page.files('');
    const lead = page.files('中音笙首调带主旋律'), plain = page.files('中音笙首调不带主旋律');
    assert.ok(lead.length && plain.length); assert.ok(!lead.some(f => plain.includes(f)));
    for (const q of ['中音笙首調帶主旋律','中音笙首调帶主旋律']) assert.deepEqual(page.files(q), lead);
    for (const q of ['中音笙首調不帶主旋律','中音笙首調無主旋律']) assert.deepEqual(page.files(q), plain);
    const second = page.files('唢呐2'); assert.ok(second.length);
    for (const q of ['嗩吶Ⅱ','嗩呐２','嗩吶 II']) assert.deepEqual(page.files(q), second);
    assert.deepEqual(page.files('嗩吶11'), []);
    assert.deepEqual(page.files(''), all); assert.deepEqual(metadata(), dataBefore);
  } finally { page.close(); }
});
test('new consumers tolerate a missing helper and retain original-language search', () => {
  for (const route of Object.keys(groups)) {
    const page = open(route, {fold: false});
    try { assert.ok(page.search(groups[route][0][0]).length > 0); }
    finally { page.close(); }
  }
});
test('all generated search pages defer the local helper before the consumer and version both assets', () => {
  const consumers = new Set(['/scores/filters.js', '/scores/events/calendar.js', '/scores/repertoire-index/repertoire.js']);
  const htmlFiles = directory => readdirSync(directory, {withFileTypes: true}).flatMap(entry =>
    entry.isDirectory() ? htmlFiles(join(directory, entry.name)) : entry.name === 'index.html' ? [join(directory, entry.name)] : []);
  let pages = 0;
  for (const file of htmlFiles(join(root, 'scores'))) {
    const scripts = [...readFileSync(file, 'utf8').matchAll(/<script\b([^>]*)src="([^"]+)"([^>]*)>/g)];
    const matched = scripts.filter(m => consumers.has(new URL(m[2], 'https://example.org').pathname));
    if (!matched.length) continue;
    pages += 1;
    const helpers = scripts.filter(m => new URL(m[2], 'https://example.org').pathname === '/scores/search-han.js');
    assert.equal(helpers.length, 1, file);
    for (const m of [...helpers, ...matched]) {
      assert.match(m[1] + m[3], /\bdefer\b/, file); assert.match(m[2], /\?v=[a-f0-9]{12}$/, file);
    }
    assert.ok(helpers[0].index < matched[0].index, file);
  }
  assert.ok(pages > 70);
});

