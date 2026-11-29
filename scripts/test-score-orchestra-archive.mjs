import test from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
import {setImmediate as yieldToEventLoop} from 'node:timers/promises';
import {JSDOM} from 'jsdom';

const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const route = '/scores/orchestras/ustc-nmou/';
const data = JSON.parse(fs.readFileSync(path.join(root, route, 'archive.json'), 'utf8'));
const photosById = new Map(data.photos.map(photo => [photo.id, photo]));
const sourcesById = new Map(data.sources.map(source => [source.id, source]));
const script = fs.readFileSync(path.join(root, 'scores/orchestras/archive.js'), 'utf8');
const html = fs.readFileSync(path.join(root, route, 'index.html'), 'utf8');
const open = (query = '', run = true) => {
  const dom = new JSDOM(html, {url:'https://taitai2025.github.io' + route + query, runScripts:'outside-only'});
  let fetches = 0;
  dom.window.fetch = () => {fetches++;throw new Error('Archive must work offline');};
  if (run) dom.window.eval(script);
  const doc = dom.window.document;
  const q = s => doc.querySelector(s);
  const all = s => [...doc.querySelectorAll(s)];
  const change = (selector, value, type='input') => {q(selector).value=value;q(selector).dispatchEvent(new dom.window.Event(type,{bubbles:true}));};
  return {dom, doc, q, all, change, get fetches(){return fetches;}, visible:() => all('[data-archive-entry]:not([hidden])'), async close(){
    dom.window.close();
    // Closing a window does not itself drain jsdom's queued document work.
    // Finish this lifecycle before constructing the next complete page.
    await yieldToEventLoop();
  }};
};

await test('all source-backed activities and albums remain usable without JavaScript', {concurrency:false}, async () => {
  const s=open('',false);
  try {
    assert.equal(s.visible().length,data.events.length);
    assert.equal(s.q('[data-archive-form]').hidden,true);
    assert.equal(s.q('[data-archive-source-toggle]').hidden,true);
    assert.equal(s.q('[data-archive-source-list]').hidden,false);
    assert.equal(s.all('[data-archive-source-list]>li').length,data.sources.length);
    const ids=s.all('[id]').map(x=>x.id);
    assert.equal(ids.length,new Set(ids).size);
    for(const a of s.all('.orchestra-showcase a[href^="#"]'))assert.ok(s.doc.getElementById(a.hash.slice(1)),a.hash);
    assert.ok(s.q('#history').textContent.includes('2003'));
    assert.ok(s.q('#history').textContent.includes('2026'));
  } finally {await s.close();}
});

await test('programme search locates an actual concert and composes with year and category', {concurrency:false}, async () => {
  const s=open();
  try {
    s.change('[data-archive-query]','乔家大院');
    assert.ok(s.visible().some(x=>x.textContent.includes('长路启明')));
    s.change('[data-archive-year]','2026','change');
    s.change('[data-archive-category]','专场音乐会','change');
    assert.equal(s.visible().length,1);
    assert.match(s.visible()[0].textContent,/长路启明/);
    s.change('[data-archive-year]','2014','change');
    assert.equal(s.visible().length,0);
    assert.equal(s.q('[data-archive-empty]').hidden,false);
    s.q('[data-archive-reset]').click();
    assert.equal(s.visible().length,Math.min(18,data.events.length));
    assert.equal(s.doc.activeElement,s.q('[data-archive-query]'));
    assert.equal(s.fetches,0);
  } finally {await s.close();}
});

await test('year ranges, shared URLs and history navigation preserve the correct subset', {concurrency:false}, async () => {
  const s=open('?ay=2026&from=orchestra#activities');
  try {
    assert.equal(s.visible().length,data.events.filter(e=>(e.years||[e.year]).includes(2026)).length);
    s.change('[data-archive-query]','长路');
    const url=new URL(s.dom.window.location.href);
    assert.equal(url.searchParams.get('from'),'orchestra');
    assert.equal(url.hash,'#activities');
    assert.equal(url.searchParams.get('aq'),'长路');
    s.dom.window.history.pushState({},'', '?aq=薰风&ay=2014#activities');
    s.dom.window.dispatchEvent(new s.dom.window.PopStateEvent('popstate'));
    assert.equal(s.visible().length,1);
    assert.match(s.visible()[0].textContent,/薰风入弦/);
    s.dom.window.history.pushState({},'', '?ay=2999&ac=unregistered');
    s.dom.window.dispatchEvent(new s.dom.window.PopStateEvent('popstate'));
    assert.equal(s.q('[data-archive-year]').value,'');
    assert.equal(s.q('[data-archive-category]').value,'');
  } finally {await s.close();}
});

await test('load more moves keyboard focus to newly revealed content, including the last batch', {concurrency:false}, async () => {
  const s=open();
  try {
    let previous=s.visible().length;
    const button=s.q('.archive-more button');
    while(!s.q('.archive-more').hidden){
      button.focus();button.click();
      assert.equal(s.doc.activeElement,s.visible()[previous].querySelector('h3 a'));
      assert.ok(s.visible().length>previous);
      previous=s.visible().length;
    }
    assert.equal(previous,data.events.length);
    assert.ok(s.doc.activeElement.closest('[data-archive-entry]'));
  } finally {await s.close();}
});

await test('source disclosure is accessible, restores its full list, and search input stays text', {concurrency:false}, async () => {
  const s=open();
  try {
    const button=s.q('[data-archive-source-toggle]');
    assert.equal(button.getAttribute('aria-expanded'),'false');
    button.click();
    assert.equal(button.getAttribute('aria-expanded'),'true');
    assert.equal(s.q('[data-archive-source-list]').hidden,false);
    const count=s.all('img').length;
    s.change('[data-archive-query]','<img src=x onerror=alert(1)>');
    assert.equal(s.all('img').length,count);
    assert.equal(s.visible().length,0);
    const submit=new s.dom.window.Event('submit',{bubbles:true,cancelable:true});
    s.q('[data-archive-form]').dispatchEvent(submit);
    assert.ok(submit.defaultPrevented);
  } finally {await s.close();}
});

await test('every detail contains its own images, programme evidence and canonical URL', {concurrency:false}, async () => {
  // Static documents need one inert window, not a new browser realm per event.
  // document.open/write/close still parses each entire HTML document, including
  // its head, metadata and body, while replacing the previous page completely.
  const dom=new JSDOM('');
  try {
    for(const event of data.events){
      const target=route+'events/'+event.id+'/';
      const source=fs.readFileSync(path.join(root,target,'index.html'),'utf8');
      dom.reconfigure({url:'https://taitai2025.github.io'+target});
      const doc=dom.window.document;
      doc.open();
      doc.write(source);
      doc.close();
      assert.equal(doc.querySelector('link[rel=canonical]').getAttribute('href'),'https://taitai2025.github.io'+target);
      assert.equal(doc.querySelector('h1').textContent,event.title);
      const ids=[...doc.querySelectorAll('[id]')].map(x=>x.id);
      assert.equal(ids.length,new Set(ids).size,event.id);
      for(const pid of event.photoIds||[]){
        const photo=photosById.get(pid);
        const figure=doc.getElementById('photo-'+pid);
        assert.ok(figure,event.id+' image '+pid);
        assert.equal(figure.querySelector('img').getAttribute('src'),photo.src);
        assert.ok(photo.eventIds.includes(event.id));
      }
      if(!(event.photoIds||[]).length)assert.equal(doc.querySelector('meta[property="og:image"]'),null,'Do not borrow a different event photo');
      if(event.programme){
        assert.equal(doc.querySelectorAll('.archive-song-list>li').length,event.programme.items.length);
        const programmeLinks=new Set([...doc.querySelectorAll('#programme a[href]')].map(a=>a.getAttribute('href')));
        for(const song of event.programme.items){
          for(const sid of song.sourceIds||[]){
            const ref=sourcesById.get(sid);
            assert.ok(programmeLinks.has(ref.url),event.id+' omitted song evidence '+sid);
          }
        }
        if(!event.programme.ordered)assert.equal(doc.querySelector('.archive-song-list').tagName,'UL');
      }
      for(const a of doc.querySelectorAll('.archive-event-page a[href^="#"]'))assert.ok(doc.getElementById(a.getAttribute('href').slice(1)));
      await yieldToEventLoop();
    }
  } finally {
    dom.window.close();
    await yieldToEventLoop();
  }
});

await test('archive routes are discoverable and print CSS does not report a partial filtered result', {concurrency:false}, () => {
  const sitemap=fs.readFileSync(path.join(root,'scores/sitemap.xml'),'utf8');
  for(const event of data.events)assert.ok(sitemap.includes('https://taitai2025.github.io'+route+'events/'+event.id+'/'));
  const css=fs.readFileSync(path.join(root,'scores/orchestras/archive.css'),'utf8');
  const print=css.slice(css.indexOf('@media print'));
  assert.ok(print.includes('.archive-event-card[hidden]{display:flex!important}'));
  assert.ok(print.includes('.archive-filter-status{display:none!important}'));
  assert.ok(print.includes('[data-archive-source-list][hidden]{display:block!important}'));
});
