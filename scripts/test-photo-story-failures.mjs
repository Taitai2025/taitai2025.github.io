import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import {createRequire} from 'node:module';
import {fileURLToPath} from 'node:url';
import {setImmediate} from 'node:timers/promises';
const root=path.resolve(path.dirname(fileURLToPath(import.meta.url)),'..');
const reference=process.env.PHOTO_REFERENCE_ROOT || root;
const require=createRequire(path.join(reference,'package.json'));
const {JSDOM}=require('jsdom');
const script=fs.readFileSync(path.join(root,'scores/orchestras/showcase.js'),'utf8');
const source=fs.readFileSync(path.join(reference,'scores/orchestras/hzau-xinxian-orchestra/index.html'),'utf8');
const parsed=new JSDOM(source);
const markup=parsed.window.document.querySelector('[data-photo-story]').outerHTML;
parsed.window.close();
let passed=0,failed=0;
function surface({initialFailure=false,reduced=true}={}) {
  const dom=new JSDOM(markup,{runScripts:'outside-only'}),w=dom.window,d=w.document;
  const q=s=>d.querySelector(s),frames=[...d.querySelectorAll('[data-photo-frame]')];
  const jobs=new Map();let id=0;
  w.setTimeout=(fn,delay)=>{jobs.set(++id,{fn,delay});return id};w.clearTimeout=id=>jobs.delete(id);
  w.matchMedia=()=>({matches:reduced});Object.defineProperty(d,'hidden',{value:false});
  frames.forEach((frame,n)=>{const img=frame.querySelector('img');img.testFail=initialFailure&&n===0;
    Object.defineProperty(img,'complete',{get:()=>true});Object.defineProperty(img,'naturalWidth',{get:()=>img.testFail?0:766});
    img.decode=async()=>{if(img.testFail)throw Error('Synthetic image failure')};
  });
  w.eval(script);
  return {w,d,q,frames,jobs,close:()=>w.close(),fire(delay){const job=[...jobs].find(([,j])=>j.delay===delay);assert.ok(job,'Expected timer '+delay);jobs.delete(job[0]);job[1].fn();}};
}
async function check(name,fn){try{await fn();passed++;console.log('PASS '+name)}catch(e){failed++;console.error('FAIL '+name+'\n'+e.stack)}}
function assertVisible(s,pattern){const n=s.q('[data-photo-announcement]');assert.equal(n.classList.contains('sr-only'),false,'Sighted readers need the error');assert.match(n.textContent,pattern);assert.equal(n.getAttribute('role'),'status');}
await check('failed manual next keeps photograph and caption and explains failure visibly',async()=>{
 const s=surface();try{const caption=s.frames[0].querySelector('figcaption').textContent;s.frames[1].querySelector('img').testFail=true;s.q('[data-photo-next]').click();await setImmediate();
 assert.equal(s.q('[data-photo-count]').textContent,'1 / 3');assert.equal(s.frames[0].querySelector('figcaption').textContent,caption);assertVisible(s,/这张照片没加载出来.*换一张/);assert.equal(s.frames[0].hasAttribute('inert'),false);
 }finally{s.close()}
});
await check('an image already failed before deferred initialization has a visible recovery path',async()=>{
 const s=surface({initialFailure:true});try{assertVisible(s,/当前照片没加载出来.*上一张或下一张/);assert.equal(s.q('[data-photo-story]').dataset.photoPlayback,'paused');assert.equal(s.q('[data-photo-controls]').hidden,false);assert.ok(s.frames[0].querySelector('a[href]'))}finally{s.close()}
});
await check('initial image error after initialization is handled without a caption swap',async()=>{
 const s=surface({reduced:false});try{const img=s.frames[0].querySelector('img');img.testFail=true;img.dispatchEvent(new s.w.Event('error'));assertVisible(s,/当前照片没加载出来/);assert.equal(s.q('[data-photo-count]').textContent,'1 / 3');assert.equal(s.q('[data-photo-story]').dataset.photoPlayback,'paused');assert.ok(![...s.jobs.values()].some(j=>j.delay===10000));}finally{s.close()}
});
await check('manual recovery clears the visible warning and preserves caption announcement and focus',async()=>{
 const s=surface({initialFailure:true});try{s.q('[data-photo-next]').focus();s.q('[data-photo-next]').click();await setImmediate();assert.equal(s.q('[data-photo-count]').textContent,'2 / 3');assert.equal(s.q('[data-photo-announcement]').classList.contains('sr-only'),true);assert.match(s.q('[data-photo-announcement]').textContent,/第 2 张，共 3 张/);assert.equal(s.d.activeElement,s.q('[data-photo-next]'));assert.equal(s.frames[0].hasAttribute('inert'),true);assert.equal(s.frames[1].hasAttribute('inert'),false)}finally{s.close()}
});
await check('failed automatic advance pauses with the same visible explanation',async()=>{
 const s=surface({reduced:false});try{s.frames[1].querySelector('img').testFail=true;s.fire(10000);await setImmediate();assertVisible(s,/这张照片没加载出来.*换一张/);assert.equal(s.q('[data-photo-story]').dataset.photoPlayback,'paused');assert.equal(s.q('[data-photo-count]').textContent,'1 / 3');}finally{s.close()}
});
await check('resuming after a failed automatic advance keeps a visible explanation on the next attempt',async()=>{
 const s=surface({reduced:false});try{s.frames[1].querySelector('img').testFail=true;s.fire(10000);await setImmediate();s.q('[data-photo-toggle]').click();s.fire(10000);await setImmediate();assertVisible(s,/这张照片没加载出来.*换一张/);assert.equal(s.q('[data-photo-story]').dataset.photoPlayback,'paused');assert.equal(s.q('[data-photo-count]').textContent,'1 / 3');}finally{s.close()}
});
await check('inactive frame errors do not claim the displayed image failed',async()=>{
 const s=surface();try{s.frames[2].querySelector('img').dispatchEvent(new s.w.Event('error'));assert.equal(s.q('[data-photo-announcement]').textContent,'');assert.equal(s.q('[data-photo-announcement]').classList.contains('sr-only'),true)}finally{s.close()}
});
console.log(`${passed}/${passed+failed} photo failure checks passed`);if(failed)process.exitCode=1;
