import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {test} from 'node:test';
import {JSDOM} from 'jsdom';

const route = '/scores/repertoire-index/';
const origin = 'https://taitai2025.github.io';
const html = readFileSync(new URL('../scores/repertoire-index/index.html', import.meta.url), 'utf8');
const code = readFileSync(new URL('../scores/search-han.js', import.meta.url), 'utf8') + '\n'
  + readFileSync(new URL('../scores/repertoire-index/repertoire.js', import.meta.url), 'utf8');

function openPage(parameters = '') {
  return new JSDOM(html, {url: `${origin}${route}${parameters}`, runScripts: 'outside-only'}).window;
}

test('programme archive and source links remain readable without JavaScript', () => {
  const window = openPage();
  try {
    const doc = window.document;
    const groups = [...doc.querySelectorAll('[data-repertoire-card]')];
    assert.ok(groups.some(card => card.dataset.orchestra === 'ustc-nmou'));
    const npu = groups.find(card => card.dataset.orchestra === 'npu-folk-orchestra' && card.dataset.year === '2023');
    assert.ok(npu);
    assert.equal(npu.querySelectorAll('[data-repertoire-song]').length, 4);
    assert.ok(npu.querySelector('a[href="https://ysjyzx.nwpu.edu.cn/info/1064/7012.htm"]'));
    assert.equal(doc.querySelector('link[rel=canonical]').href, origin + route);
    assert.equal(doc.querySelector('meta[property="og:image"]').content, origin + '/assets/images/music/nmou-archive-p-ustc-2023-heyinian-01.webp');
    assert.ok(doc.querySelector('meta[property="og:image:alt"]').content.includes('学生民族乐团'));
    assert.equal(doc.querySelector('meta[name="twitter:card"]').content, 'summary_large_image');
  } finally { window.close(); }
});

test('keyword, orchestra and year compose, keep programme context and support reset', () => {
  const params = new URLSearchParams({q: '《春节序曲》', orchestra: 'npu-folk-orchestra', year: '2023'});
  const window = openPage(`?${params}`);
  try {
    const doc = window.document;
    window.eval(code);
    const visibleCards = () => [...doc.querySelectorAll('[data-repertoire-card]:not([hidden])')];
    const matched = visibleCards()[0];
    assert.equal(visibleCards().length, 1);
    assert.ok(matched.open);
    assert.equal(matched.querySelectorAll('[data-repertoire-song]').length, 4);
    assert.equal(matched.querySelectorAll('.repertoire-match').length, 1);
    assert.ok(matched.querySelector('.repertoire-match a[href^="/scores/search/?q="]'));
    const form = doc.querySelector('[data-repertoire-form]');
    const keyword = form.elements.namedItem('q');
    keyword.value = '查不到的曲目';
    keyword.dispatchEvent(new window.Event('input', {bubbles: true}));
    assert.equal(visibleCards().length, 0);
    assert.equal(doc.querySelector('[data-repertoire-empty]').hidden, false);
    form.reset();
    assert.equal(visibleCards().length, doc.querySelectorAll('[data-repertoire-card]').length);
    assert.equal(window.location.search, '');
    assert.equal(doc.activeElement, keyword);
  } finally { window.close(); }
});

test('the index contains all five pilot orchestras and keeps each published programme source', () => {
  const window=openPage();
  try {
    const d=window.document;
    const cards=[...d.querySelectorAll('[data-repertoire-card]')];
    assert.deepEqual([...new Set(cards.map(card=>card.dataset.orchestra))].sort(),['hzau-xinxian-orchestra','npu-folk-orchestra','tsinghua-folk-orchestra','ucas-ethnic-orchestra','ustc-nmou']);
    const tsinghua = cards.filter(card => card.dataset.orchestra === 'tsinghua-folk-orchestra');
    assert.ok(tsinghua.length >= 6);
    assert.ok(tsinghua.some(card => /华夏炫音/.test(card.textContent) && /花好月圆/.test(card.textContent)));
    assert.ok(cards.every(card=>card.querySelector('.repertoire-card-footer a[href]')));
    assert.ok(cards.find(card=>/青风抚乐/.test(card.textContent))?.querySelector('[data-repertoire-song*="湘西风情"]'));
    const titles=cards.map(card=>card.querySelector('summary strong').textContent);
    assert.ok(titles.some(title=>title.includes('盛世国乐')));
    assert.ok(titles.some(title=>title.includes('Temple University')));
    assert.ok(!titles.some(title=>title.includes('聆冬映雪') || title.includes('山语新音') || title.includes('廿载长歌')));
    assert.ok(!titles.some(title=>title.includes('参评作品')));
    for (const [title, count] of [['飒沓古今',12],['廿念不忘',9],['闻声而来',7]]) {
      const concert=cards.find(card=>card.dataset.orchestra==='ucas-ethnic-orchestra' && card.querySelector('summary strong').textContent.includes(title));
      assert.equal(concert?.querySelectorAll('[data-repertoire-song]').length,count);
    }
    assert.ok(cards.every(card=>card.querySelectorAll('[data-repertoire-song]').length>=3));
    assert.equal(d.querySelector('a[href*="nmou-2025-guo44"]'),null);
  } finally { window.close(); }
});

test('a score page links to its known programme titles and precise search', () => {
  const page = readFileSync(new URL('../scores/work/wode-zuguo/index.html', import.meta.url), 'utf8');
  const window = new JSDOM(page, {url: `${origin}/scores/work/wode-zuguo/`}).window;
  try {
    const doc = window.document;
    const section = doc.querySelector('#campus-programmes');
    assert.ok(doc.querySelector('a[href$="#campus-programmes"]'));
    assert.ok(section.querySelectorAll('li').length >= 3);
    const link = [...section.querySelectorAll('a')].find(anchor => anchor.pathname === route);
    const exactQuery = new URL(link.href).searchParams;
    assert.equal(exactQuery.get('q'), '我的祖国');
    assert.equal(exactQuery.get('match'), 'title');
    assert.ok(!section.querySelector('a[href="/scores/work/wode-zuguo/"]'));
  } finally { window.close(); }
});

test('exact work searches match full titles only and can return to broader results', () => {
  const params = new URLSearchParams({q: '《我的祖國》', match: 'title'});
  const window = openPage(`?${params}`);
  try {
    const doc = window.document;
    const original = [...doc.querySelectorAll('[data-repertoire-card]')];
    const count = original.filter(card => card.querySelector('[data-repertoire-title="我的祖国"]')).length;
    assert.ok(count >= 3);
    const other = original.find(card => !card.querySelector('[data-repertoire-title="我的祖国"]'));
    const extra = other.querySelector('[data-repertoire-song]');
    extra.dataset.repertoireTitle = '我的祖国交响曲';
    extra.dataset.repertoireSong = '我的祖国交响曲 改编';
    window.eval(code);
    const visibleCards = () => [...doc.querySelectorAll('[data-repertoire-card]:not([hidden])')];
    assert.equal(visibleCards().length, count);
    assert.ok(other.hidden);
    assert.ok(visibleCards().every(card => card.open && card.querySelector('.repertoire-match[data-repertoire-title="我的祖国"]')));
    const form = doc.querySelector('[data-repertoire-form]');
    const exact = form.elements.namedItem('exact');
    assert.ok(exact.checked);
    exact.click();
    assert.ok(!other.hidden);
    assert.ok(!new URL(window.location.href).searchParams.has('match'));
    form.reset();
    assert.equal(window.location.search, '');
    assert.equal(visibleCards().length, original.length);
  } finally { window.close(); }
});
