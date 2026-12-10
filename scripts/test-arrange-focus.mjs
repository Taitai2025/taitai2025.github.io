import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { createRequire } from 'node:module';
import { test } from 'node:test';
import * as assignment from '../scores/tools/arrange/assignment.mjs';
import * as musicxml from '../scores/tools/arrange/musicxml.mjs';
import * as scoreFile from '../scores/tools/arrange/score-file.mjs';
import * as instruments from '../scores/tools/arrange/instruments.mjs';
import * as project from '../scores/tools/arrange/project.mjs';

const { JSDOM } = createRequire(import.meta.url)('jsdom');
const html = readFileSync(new URL('../scores/tools/arrange/index.html', import.meta.url), 'utf8');
const source = readFileSync(new URL('../scores/tools/arrange/app.mjs', import.meta.url), 'utf8')
  .replace(/^import .*;\r?\n/gm, '');

function page() {
  const dom = new JSDOM(html, {url: 'https://taitai2025.github.io/scores/tools/arrange/', runScripts: 'outside-only'});
  Object.assign(dom.window, assignment, musicxml, scoreFile, instruments, project);
  const previousParser = globalThis.DOMParser;
  globalThis.DOMParser = dom.window.DOMParser;
  dom.window.eval(source);
  const { document } = dom.window;
  return {
    dom, document,
    rows: () => [...document.querySelectorAll('.seat')],
    remove(index) {
      const button = this.rows()[index].querySelector('button');
      button.focus(); button.click();
    },
    close() {
      if (previousParser === undefined) delete globalThis.DOMParser;
      else globalThis.DOMParser = previousParser;
      dom.window.close();
    },
  };
}

for (const [name, index] of [['first', 0], ['middle', 2], ['last', 5]]) {
  test(`removing the ${name} seat moves focus to the adjacent surviving seat and preserves its values`, () => {
    const p = page();
    try {
      const before = p.rows();
      assert.equal(before.length, 6);
      const nextIndex = index === before.length - 1 ? index - 1 : index + 1;
      const expected = before[nextIndex].querySelector('select').getAttribute('aria-label');
      const range = before[nextIndex].querySelector('input');
      range.value = 'A3'; range.dispatchEvent(new p.dom.window.Event('input', {bubbles: true}));
      p.remove(index);
      const after = p.rows();
      assert.equal(after.length, 5);
      const target = after[Math.min(index, after.length - 1)];
      assert.equal(p.document.activeElement, target.querySelector('select'));
      assert.equal(p.document.activeElement.getAttribute('aria-label'), expected);
      assert.equal(target.querySelector('input').value, 'A3');
      assert.equal(p.document.querySelector('#result-wrap').hidden, true);
    } finally { p.close(); }
  });
}

test('removing the last remaining seat focuses Add, then the added seat can be edited immediately', () => {
  const p = page();
  try {
    while (p.rows().length) p.remove(p.rows().length - 1);
    const add = p.document.querySelector('#add-seat');
    assert.equal(p.document.activeElement, add);
    assert.equal(add.disabled, false);
    assert.equal(p.document.querySelector('#solve').disabled, true);
    add.click();
    assert.equal(p.rows().length, 1);
    assert.equal(p.document.activeElement, p.rows()[0].querySelector('select'));
    assert.equal(p.document.activeElement.getAttribute('aria-label'), '席位 7 乐器');
  } finally { p.close(); }
});

test('the normal demo can be matched, then removing a seat invalidates and recomputes the result', async () => {
  const p = page();
  try {
    p.document.querySelector('#demo').click();
    for (let i = 0; i < 50 && p.document.querySelector('#solve').disabled; i++) {
      await new Promise(resolve => setTimeout(resolve, 10));
    }
    const solve = p.document.querySelector('#solve');
    assert.equal(solve.disabled, false);
    solve.click();
    assert.equal(p.document.querySelector('#result-wrap').hidden, false);
    assert.match(p.document.querySelector('#result-status').textContent, /必保留 3\/3/u);
    assert.equal(p.document.querySelectorAll('#result-rows tr').length, 3);
    p.remove(1);
    assert.equal(p.document.querySelector('#result-wrap').hidden, true);
    assert.equal(p.document.activeElement, p.rows()[1].querySelector('select'));
    solve.click();
    assert.equal(p.document.querySelector('#result-wrap').hidden, false);
    assert.equal(p.document.querySelectorAll('#result-rows tr').length, 3);
  } finally { p.close(); }
});
