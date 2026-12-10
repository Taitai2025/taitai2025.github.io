import { createHash, webcrypto } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { createRequire } from 'node:module';
import { test } from 'node:test';
import assert from 'node:assert/strict';
import {resolve} from 'node:path';
import {fileURLToPath} from 'node:url';

const require = createRequire(import.meta.url);
const { JSDOM, VirtualConsole } = require('jsdom');
const root=process.env.SCORE_TEST_ROOT || fileURLToPath(new URL('../',import.meta.url));
const page = readFileSync(resolve(root,'scores/work/huahaoyueyuan/index.html'), 'utf8');
const script = readFileSync(resolve(root,'scores/part-pdf.js'), 'utf8');
const slug = 'huahaoyueyuan';
const raw = 'https://raw.githubusercontent.com/Taitai2025/taitai2025.github.io/score-pdf-files/';
const path = 'parts/huahaoyueyuan/minyue-jianpu-20261127-abcdef0123456789/0001.pdf';
const example = Uint8Array.from(Buffer.from('%PDF-1.7\nsynthetic fixture'));
const sha256 = createHash('sha256').update(example).digest('hex');
const settle = () => new Promise(resolve => setTimeout(resolve, 20));

function waitForPreview(window) {
  const status = window.document.querySelector('#part-pdf-status');
  assert.ok(status, 'the preview must have a status message');
  if (!status.textContent.startsWith('正在')) return Promise.resolve();
  return new Promise((resolve, reject) => {
    const observer = new window.MutationObserver(() => {
      if (status.textContent.startsWith('正在')) return;
      clearTimeout(timeout);
      observer.disconnect();
      resolve();
    });
    const timeout = setTimeout(() => {
      observer.disconnect();
      reject(new Error('The PDF preview did not reach a completed state'));
    }, 2_000);
    observer.observe(status, {childList: true, characterData: true, subtree: true});
  });
}

function setup({manifestStatus = 200, indexStatus = 200, pdfViewerEnabled = true,
  rejectPDF = false, corruptPDF = false, compact = false, pendingIndex = null, fastTimeout = false,
  digestBarrier = null, pendingPDF = null, tag = 'minyue-jianpu-20261127'} = {}) {
  const dom = new JSDOM(page, {
    url: 'https://taitai2025.github.io/scores/work/huahaoyueyuan/',
    runScripts: 'outside-only',
    virtualConsole: new VirtualConsole(),
  });
  const { window } = dom;
  if (fastTimeout) {
    const delay = window.setTimeout.bind(window);
    window.setTimeout = (callback, time, ...args) => delay(callback, time === 12_000 ? 4 : time, ...args);
  }
  const parts = [...window.document.querySelectorAll('[data-filename]')];
  const [valid, wrongPages, wrongTag, wrongWork] = parts;
  const requestedPDF = path.replace('minyue-jianpu-20261127', tag);
  window.document.querySelector('[data-part-work]').dataset.partTags = tag;
  const asset = row => ({path: requestedPDF, sha256, bytes: example.length, pages: Number(row.dataset.partPages)});
  const manifest = {
    [slug]: {
      [valid.dataset.filename]: asset(valid),
      [wrongPages.dataset.filename]: {...asset(wrongPages), pages: -1},
      [wrongTag.dataset.filename]: {...asset(wrongTag), path: requestedPDF.replace(tag, 'minyue-jianpu-20261125')},
      [wrongWork.dataset.filename]: {...asset(wrongWork), path: requestedPDF.replace(slug, 'qin-bingmayong')},
    },
  };
  const stats = {calls: [], revoked: [], blob: null};
  const deadlines=new Map();let timerSerial=100000;
  const nativeTimeout=window.setTimeout.bind(window),nativeClear=window.clearTimeout.bind(window);
  window.setTimeout=(callback,time,...args)=>{
    if(time===30_000){const id=++timerSerial;deadlines.set(id,()=>callback(...args));return id;}
    return nativeTimeout(callback,time,...args);
  };
  window.clearTimeout=id=>{if(!deadlines.delete(id))nativeClear(id);};
  stats.deadlines=deadlines;stats.expire=()=>{const [id,callback]=deadlines.entries().next().value;deadlines.delete(id);callback();};
  Object.defineProperty(window.navigator, 'pdfViewerEnabled', {value: pdfViewerEnabled});
  window.matchMedia = () => ({matches: compact});
  Object.defineProperty(window.crypto, 'subtle', {value: digestBarrier ? {
    async digest(...args) {
      await digestBarrier();
      return webcrypto.subtle.digest(...args);
    },
  } : webcrypto.subtle});
  window.HTMLDialogElement.prototype.showModal = function () { this.open = true; };
  window.URL.createObjectURL = blob => {
    stats.blob = blob;
    return 'blob:https://taitai2025.github.io/test-pdf';
  };
  window.URL.revokeObjectURL = url => stats.revoked.push(url);
  window.fetch = async (url, options) => {
    stats.calls.push({url, options});
    if (url.endsWith(`direct-parts/${slug}/${tag}.json`)) {
      const status = pendingIndex ? await pendingIndex(options.signal) : indexStatus;
      return {ok: status === 200, json: async () => manifest};
    }
    if (url.endsWith('direct-parts.json')) {
      return {ok: manifestStatus === 200, json: async () => manifest};
    }
    assert.equal(url, raw + requestedPDF);
    if (rejectPDF) throw new Error('simulated network failure');
    const data = example.slice();
    if (corruptPDF) data[data.length - 1] ^= 1;
    if (pendingPDF) return pendingPDF(options.signal,data);
    return {ok: true, arrayBuffer: async () => data.buffer};
  };
  window.eval(script);
  return {dom, window, valid, stats};
}

test('a stalled PDF response exits loading at the transfer deadline, preserving the original download', async () => {
  let attempts=0, aborted=false;
  const {dom,window,valid,stats}=setup({pendingPDF:(signal,data)=>{
    attempts++;
    if(attempts>1)return {ok:true,arrayBuffer:async()=>data.buffer};
    return new Promise((resolve,reject)=>signal.addEventListener('abort',()=>{aborted=true;reject(signal.reason);},{once:true}));
  }});
  try {
    await settle();valid.querySelector('a').click();await settle();
    assert.equal(stats.deadlines.size,1);
    stats.expire();await waitForPreview(window);
    assert.equal(aborted,true);
    const dialog=window.document.querySelector('dialog');
    assert.match(dialog.querySelector('#part-pdf-status').textContent,/PDF 暂时打开不了/);
    assert.equal(dialog.querySelector('[data-part-pdf-download]').href,raw+path);
    assert.equal(dialog.querySelector('iframe').hidden,true);assert.equal(stats.blob,null);
    dialog.open=false;dialog.dispatchEvent(new window.Event('close'));
    valid.querySelector('a').click();await waitForPreview(window);
    assert.match(dialog.querySelector('iframe').src,/^blob:/);
    assert.equal(stats.deadlines.size,0);
  } finally {dom.window.close();}
});
test('the deadline also covers an HTTP response whose body never finishes', async () => {
  let aborted=false;
  const {dom,window,valid,stats}=setup({pendingPDF:signal=>({ok:true,arrayBuffer:()=>new Promise((resolve,reject)=>{
    signal.addEventListener('abort',()=>{aborted=true;reject(signal.reason);},{once:true});
  })})});
  try {
    await settle();valid.querySelector('a').click();await settle();
    assert.equal(stats.deadlines.size,1);stats.expire();await waitForPreview(window);
    assert.equal(aborted,true);assert.equal(stats.deadlines.size,0);
    assert.equal(window.document.querySelector('iframe').hidden,true);
    assert.equal(stats.blob,null);
  } finally {dom.window.close();}
});
test('completed transfer clears the timer before verification, mobile reading or password waiting', async () => {
  let release, started;
  const barrier=new Promise(resolve=>{release=resolve;}),begun=new Promise(resolve=>{started=resolve;});
  const {dom,window,valid,stats}=setup({compact:true,digestBarrier:()=>{started();return barrier;}});
  try {
    await settle();valid.querySelector('a').click();await begun;
    assert.equal(stats.deadlines.size,0,'the transport timer must not reach local verification or reading');
    release();await waitForPreview(window);
    assert.equal(stats.deadlines.size,0);
    assert.equal(window.document.querySelector('[data-part-pdf-new-tab]').hidden,false);
  } finally {release();dom.window.close();}
});
test('a closed expired request cannot overwrite the next successful preview when its rejection arrives late', async () => {
  let rejectOld, attempts=0;
  const {dom,window,valid,stats}=setup({pendingPDF:(signal,data)=>{
    if(++attempts===1)return new Promise((resolve,reject)=>{rejectOld=reject;});
    return {ok:true,arrayBuffer:async()=>data.buffer};
  }});
  try {
    await settle();valid.querySelector('a').click();await settle();
    assert.equal(stats.deadlines.size,1);stats.expire();
    const dialog=window.document.querySelector('dialog');
    dialog.open=false;dialog.dispatchEvent(new window.Event('close'));
    valid.querySelector('a').click();await waitForPreview(window);
    const message=dialog.querySelector('#part-pdf-status').textContent;
    assert.equal(dialog.querySelector('iframe').hidden,false);
    rejectOld(new Error('late rejection'));await settle();
    assert.equal(dialog.querySelector('#part-pdf-status').textContent,message);
    assert.equal(dialog.querySelector('iframe').hidden,false);
  } finally {rejectOld?.(new Error('cleanup'));dom.window.close();}
});
