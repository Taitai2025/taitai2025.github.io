import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import {createRequire} from 'node:module';
import {fileURLToPath} from 'node:url';
import {setImmediate} from 'node:timers/promises';
const root=path.resolve(path.dirname(fileURLToPath(import.meta.url)),'..');
const reference=process.env.FORUM_REFERENCE_ROOT||root;
const {JSDOM}=createRequire(path.join(reference,'package.json'))('jsdom');
const html=fs.readFileSync(path.join(root,'scores/community/index.html'),'utf8');
const script=fs.readFileSync(path.join(root,'scores/community/forum.js'),'utf8');
const fold=fs.readFileSync(path.join(reference,'scores/search-han.js'),'utf8');
const record=(number=35,title='我的樂團排練故事')=>({number,title,category:'分享我的民乐故事',author:'SyntheticAuthor',updated:'2026-12-10T02:00:00Z',replies:0});
const feed=threads=>({version:1,threads});
function surface({inline=true,abort=true,copy='reject',legacy=false}={}){
 const dom=new JSDOM(html,{url:'https://taitai2025.github.io/scores/community/',runScripts:'outside-only'});const w=dom.window,d=w.document,q=s=>d.querySelector(s);
 if(!inline)q('[data-forum-initial]')?.remove();
 w.AbortSignal={};if(!abort)w.AbortController=undefined;
 const pending=[],timers=new Map();let next=0;
 w.setTimeout=(fn,delay)=>{timers.set(++next,{fn,delay});return next};w.clearTimeout=id=>timers.delete(id);
 w.fetch=(url,options)=>new Promise((resolve,reject)=>pending.push({url,options,resolve:index=>resolve({ok:true,json:async()=>index}),reject}));
 const copies=[];let finishCopy;
 Object.defineProperty(w.navigator,'clipboard',{value:copy==='missing'?undefined:{writeText:text=>{copies.push(text);if(copy==='pending')return new Promise(resolve=>{finishCopy=resolve});return copy==='success'?Promise.resolve():Promise.reject(Error('Synthetic clipboard failure'))}},configurable:true});
 d.execCommand=()=>legacy;
 w.eval(fold);w.eval(script);
 return{w,d,q,dom,pending,timers,copies,finishCopy:()=>finishCopy(),close:()=>w.close(),live:()=>pending.find(x=>x.url.includes('forum-public-index')),snapshot:()=>pending.find(x=>x.url.includes('forum-snapshot')),type(selector,text){const x=q(selector);x.value=text;x.dispatchEvent(new w.Event('input',{bubbles:true}))},save(){q('[data-signature-form]').dispatchEvent(new w.Event('submit',{bubbles:true,cancelable:true}))},fill(nick='旧昵称'){for(const[key,value]of Object.entries({school:'国科大',instrument:'高音笙',nickname:nick}))q('[data-signature-form]').elements.namedItem(key).value=value;this.save()}};
}
let passed=0,failed=0;
async function test(name,fn){try{await fn();passed++;console.log('PASS '+name)}catch(e){failed++;console.error('FAIL '+name+'\n'+e.stack)}}
await test('generated page loads the shared search fold before the forum and embeds a usable snapshot',()=>{
 const d=new JSDOM(html).window.document;const scripts=[...d.querySelectorAll('script[src]')].map(n=>n.getAttribute('src'));
 assert.ok(scripts.findIndex(s=>s.includes('search-han.js'))<scripts.findIndex(s=>s.includes('/forum.js')));
 assert.equal(JSON.parse(d.querySelector('[data-forum-initial]').textContent).version,1);
});
await test('no AbortSignal.timeout still starts live load and leaves the saved list searchable',async()=>{const s=surface();try{assert.ok(s.live());assert.equal(s.q('[data-forum-filter]').hidden,false);s.live().resolve(feed([record()]));await setImmediate();assert.match(s.q('[data-forum-list]').textContent,/我的樂團/)}finally{s.close()}});
await test('mixed traditional and simplified searches preserve displayed source titles',async()=>{const s=surface();try{s.live().resolve(feed([record()]));await setImmediate();for(const query of ['乐团排练','樂團排練','乐團排练']){s.type('[name=q]',query);assert.equal(s.q('[data-forum-list]').children.length,1);assert.match(s.q('[data-forum-list]').textContent,/我的樂團排練故事/)} }finally{s.close()}});
await test('legacy markup loads both sources concurrently and late snapshot never overwrites live',async()=>{const s=surface({inline:false});try{assert.equal(s.pending.length,2);s.live().resolve(feed([record(88,'最新讨论')]));await setImmediate();s.snapshot().resolve(feed([record(35,'旧快照')]));await setImmediate();assert.match(s.q('[data-forum-list]').textContent,/最新讨论/);assert.doesNotMatch(s.q('[data-forum-list]').textContent,/旧快照/)}finally{s.close()}});
await test('a valid empty live index is authoritative over later snapshot data',async()=>{const s=surface({inline:false});try{s.live().resolve(feed([]));await setImmediate();s.snapshot().resolve(feed([record()]));await setImmediate();assert.equal(s.q('[data-forum-list]').children.length,0);assert.doesNotMatch(s.q('[data-forum-status]').textContent,/上次保存/)}finally{s.close()}});
await test('failed live refresh retains saved list, filtering and public board links',async()=>{const s=surface();try{s.live().reject(Error('offline'));await setImmediate();assert.equal(s.q('[data-forum-filter]').hidden,false);assert.match(s.q('[data-forum-status]').textContent,/上次保存/);assert.ok(s.q('#stories a[href*="/discussions/categories/"]'));assert.ok(s.q('[data-forum-list]').children.length)}finally{s.close()}});
await test('legacy double failure retains readable static links',async()=>{const s=surface({inline:false});try{s.live().reject(Error('offline'));s.snapshot().reject(Error('offline'));await setImmediate();assert.ok(s.q('[data-forum-list] a'));assert.match(s.q('[data-forum-status]').textContent,/下方话题和分区入口仍可打开/)}finally{s.close()}});
await test('without AbortController a deadline still ignores a late feed',async()=>{const s=surface({abort:false});try{const before=s.q('[data-forum-list]').textContent;const job=[...s.timers].find(([,v])=>v.delay===5500);s.timers.delete(job[0]);job[1].fn();await setImmediate();s.live().resolve(feed([record(99,'迟到结果')]));await setImmediate();assert.equal(s.q('[data-forum-list]').textContent,before);assert.equal(s.timers.size,0)}finally{s.close()}});
await test('incoming results apply current search without resetting user input',async()=>{const s=surface();try{s.type('[name=q]','不存在的词');s.live().resolve(feed([record()]));await setImmediate();assert.equal(s.q('[name=q]').value,'不存在的词');assert.equal(s.q('[data-forum-list]').children.length,0)}finally{s.close()}});
await test('unsafe-looking titles stay text and GitHub links derive only from validated numbers',async()=>{const s=surface();try{s.live().resolve(feed([record(35,'<img src=x onerror=alert(1)>')]));await setImmediate();assert.equal(s.q('[data-forum-list] img'),null);assert.equal(s.q('[data-forum-list] a').href,'https://github.com/Taitai2025/taitai2025.github.io/discussions/35')}finally{s.close()}});
await test('editing an existing signature disables copying old text until saved again',async()=>{const s=surface({copy:'success'});try{s.fill();s.type('[name=nickname]','新昵称');assert.equal(s.q('[data-signature-copy]').disabled,true);assert.equal(s.q('output').textContent,'');assert.match(s.q('[data-signature-status]').textContent,/请保存签名/);s.save();s.q('[data-signature-copy]').click();await setImmediate();assert.deepEqual(s.copies,['国科大-高音笙-新昵称'])}finally{s.close()}});
await test('copy fallback selects the exact signature and focuses it for keyboard copying',async()=>{const s=surface();try{s.fill();s.q('[data-signature-copy]').click();await setImmediate();assert.equal(s.w.getSelection().toString(),'国科大-高音笙-旧昵称');assert.equal(s.d.activeElement,s.q('output'));assert.match(s.q('[data-signature-status]').textContent,/已选中签名/)}finally{s.close()}});
await test('legacy clipboard success restores the copy control focus',async()=>{const s=surface({copy:'missing',legacy:true});try{s.fill();s.q('[data-signature-copy]').click();await setImmediate();assert.match(s.q('[data-signature-status]').textContent,/已复制/);assert.equal(s.d.activeElement,s.q('[data-signature-copy]'))}finally{s.close()}});
await test('late copy completion cannot overwrite reset or start concurrent writes',async()=>{const s=surface({copy:'pending'});try{s.fill();s.q('[data-signature-copy]').click();assert.equal(s.q('[data-signature-copy]').disabled,true);s.q('[data-signature-copy]').click();assert.equal(s.copies.length,1);s.q('[data-signature-form]').reset();s.finishCopy();await setImmediate();assert.equal(s.q('[data-signature-status]').textContent,'已清除签名。');assert.equal(s.q('[data-signature-copy]').disabled,true)}finally{s.close()}});
console.log(`${passed}/${passed+failed} forum checks passed`);if(failed)process.exitCode=1;
