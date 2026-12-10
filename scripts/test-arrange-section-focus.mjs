import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { createRequire } from 'node:module';
import { test } from 'node:test';
import { profiles, roles } from '../scores/tools/arrange/instruments.mjs';
import { midiName } from '../scores/tools/arrange/musicxml.mjs';
import { freshPlayer } from '../scores/tools/arrange/sections/setup.mjs';

const { JSDOM } = createRequire(import.meta.url)('jsdom');
const html = readFileSync(new URL('../scores/tools/arrange/sections/index.html', import.meta.url), 'utf8');
const source = readFileSync(new URL('../scores/tools/arrange/sections/view.mjs', import.meta.url), 'utf8')
  .replace(/^import .*;\r?\n/gm, '').replace(/^export /gm, '');

function page() {
  const dom = new JSDOM(html, {url: 'https://taitai2025.github.io/scores/tools/arrange/sections/', runScripts: 'outside-only'});
  Object.assign(dom.window, {profiles, roles, midiName});
  dom.window.eval(source + '\nwindow.testRenderPlayers=renderPlayers;');
  const { document } = dom.window;
  const players = ['甲', '乙', '丙'].map(name => ({...freshPlayer('qudi', name),
    secondary: 'sheng', primaryLow: 'A3', primaryHigh: 'C6',
    secondaryLow: 'C4', secondaryHigh: 'C6', absences: '3-4', pageStarts: '5, 9'}));
  let invalidations = 0;
  const invalidated = () => { invalidations += 1; };
  const repaint = () => {
    dom.window.testRenderPlayers(players, invalidated, repaint, true);
    invalidated();
  };
  repaint();
  const rows = () => [...document.querySelectorAll('.player-fields')];
  return {dom, document, players, rows,
    invalidations: () => invalidations,
    change(index, type, value) {
      const select = rows()[index].querySelectorAll('select')[type === 'primary' ? 0 : 1];
      select.focus(); select.value = value;
      select.dispatchEvent(new dom.window.Event('change', {bubbles: true}));
    },
    remove(index) {
      const button = rows()[index].querySelector('button');button.focus();button.click();
    },
    close: () => dom.window.close(),
  };
}

for (const type of ['primary', 'secondary']) {
  test(`${type} instrument changes keep focus on the same player and reset only that instrument range`, () => {
    const p = page();
    try {
      const original = structuredClone(p.players);
      const before = p.invalidations();
      p.change(1, type, 'cello');
      assert.equal(p.document.activeElement, p.rows()[1].querySelectorAll('select')[type === 'primary' ? 0 : 1]);
      assert.equal(p.document.activeElement.value, 'cello');
      const expected = {...original[1], [type]: 'cello', [type + 'Low']: '', [type + 'High']: ''};
      assert.deepEqual(p.players, [original[0], expected, original[2]]);
      assert.equal(p.invalidations(), before + 1);
    } finally { p.close(); }
  });
}

test('switching to unpitched or no secondary instrument remains operable as the range fields disappear', () => {
  const p = page();
  try {
    p.change(1, 'primary', 'percussion');
    assert.equal(p.document.activeElement, p.rows()[1].querySelectorAll('select')[0]);
    assert.equal(p.document.activeElement.value, 'percussion');
    p.change(1, 'secondary', '');
    assert.equal(p.document.activeElement, p.rows()[1].querySelectorAll('select')[1]);
    assert.equal(p.document.activeElement.value, '');
    assert.equal(p.rows()[1].querySelectorAll('input').length, 3);
    assert.equal(p.players[1].absences, '3-4');
    assert.equal(p.players[1].pageStarts, '5, 9');
    p.change(1, 'secondary', 'sheng');
    assert.equal(p.document.activeElement, p.rows()[1].querySelectorAll('select')[1]);
    assert.equal(p.rows()[1].querySelectorAll('input').length, 5);
  } finally { p.close(); }
});

for (const [name, index] of [['first', 0], ['middle', 1], ['last', 2]]) {
  test(`removing the ${name} player focuses the surviving neighbour and preserves all other player data`, () => {
    const p = page();
    try {
      const expected = structuredClone(p.players);expected.splice(index, 1);
      p.remove(index);
      assert.deepEqual(p.players, expected);
      assert.equal(p.rows().length, 2);
      assert.equal(p.document.activeElement, p.rows()[Math.min(index, 1)].querySelector('input'));
      assert.equal(p.document.activeElement.value, expected[Math.min(index, 1)].name);
    } finally { p.close(); }
  });
}

test('removing the only remaining player focuses the add-player control', () => {
  const p = page();
  try {
    while (p.players.length) p.remove(p.players.length - 1);
    assert.equal(p.document.activeElement, p.document.querySelector('#add-player'));
    assert.equal(p.document.querySelector('#add-player').disabled, false);
    assert.equal(p.rows().length, 0);
  } finally { p.close(); }
});
