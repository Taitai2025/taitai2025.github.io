import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {test} from 'node:test';
import {JSDOM} from 'jsdom';

const route = '/scores/repertoire-index/';
const origin = 'https://taitai2025.github.io';
const html = readFileSync(new URL('../scores/repertoire-index/index.html', import.meta.url), 'utf8');
const code = readFileSync(new URL('../scores/repertoire-index/repertoire.js', import.meta.url), 'utf8');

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

test('source-backed international programmes preserve the performed selections and find-score links', () => {
  const params = new URLSearchParams({q: '太阳颂', orchestra: 'cambridge-chinese-orchestra', year: '2025'});
  const window = openPage(`?${params}`);
  try {
    window.eval(code);
    const doc = window.document;
    const visible = [...doc.querySelectorAll('[data-repertoire-card]:not([hidden])')];
    assert.equal(visible.length, 1);
    assert.match(visible[0].querySelector('summary strong').textContent, /Javanese Gamelan/);
    assert.match(visible[0].querySelector('.repertoire-match').textContent, /太阳颂.*第四乐章/s);
    const link = new URL(visible[0].querySelector('.repertoire-match a').href);
    assert.equal(link.searchParams.get('q'), '太阳颂');
    const programmes = [...doc.querySelectorAll('[data-repertoire-card]')];
    const camp = programmes.filter(card => card.textContent.includes('华夏炫音·南洋续情'));
    assert.equal(camp.length, 1);
    assert.equal(camp[0].dataset.orchestra, 'xmum-yanan-chinese-orchestra');
    const malaya = programmes.find(card => card.dataset.orchestra === 'malaya-chinese-orchestra' && card.dataset.year === '2024');
    assert.ok(malaya.querySelector('[data-repertoire-song*="古槐寻根"]'));
    assert.match(malaya.querySelector('summary small').textContent, /2024 年$/);
  } finally { window.close(); }
});

test('archived repertoire distinguishes documented team performances from other acts at the same event', () => {
  const query = new URLSearchParams({q:'春江花月夜',orchestra:'stanford-baipu-chinese-music-ensemble',year:'2025'});
  const window = openPage(`?${query}`);
  try {
    window.eval(code);
    const doc = window.document;
    const stanford = [...doc.querySelectorAll('[data-repertoire-card]:not([hidden])')];
    assert.equal(stanford.length,1);
    assert.match(stanford[0].querySelector('summary strong').textContent,/Spring Serenade/);
    assert.ok(stanford[0].querySelector('a[href^="https://web.stanford.edu/"]'));
    const gala = doc.querySelector('[data-repertoire-card][data-orchestra="hkustsu-chinese-orchestra"]');
    assert.equal(gala.querySelectorAll('[data-repertoire-song]').length,4);
    assert.match(gala.textContent,/天龙八部组曲.*联奏/s);
    assert.doesNotMatch(gala.textContent,/拉德茨基/);
    const historical = doc.querySelector('[data-repertoire-card][data-orchestra="cuhk-new-asia-chinese-music-society"][data-year="1976"]');
    assert.match(historical.querySelector('[data-repertoire-song*="春江花月夜"]').textContent,/前任导师和名誉会员/);
  } finally { window.close(); }
});
