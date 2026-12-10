import {readFileSync} from 'node:fs';
import {createRequire} from 'node:module';
import {fileURLToPath} from 'node:url';
import {dirname, resolve, join} from 'node:path';
import {test} from 'node:test';
import assert from 'node:assert/strict';
const {JSDOM} = createRequire(import.meta.url)('jsdom');
const root = process.env.SCORE_TEST_ROOT || resolve(dirname(fileURLToPath(import.meta.url)), '..');
const source = readFileSync(join(root, 'scores/experience.js'), 'utf8');
const html = readFileSync(join(root, 'scores/planner/index.html'), 'utf8');
const catalogue = JSON.parse(readFileSync(join(root, 'scores/collection-index.json'), 'utf8'));
const KEY = 'guoyue.programme.v1';
const initial = {schemaVersion:1, title:'当前计划', date:'2027-01-30', notes:'保留备注',
 items:catalogue.records.slice(0,2).map(r=>({id:r.id,minutes:'3',note:'当前曲目备注'}))};
const incoming = {...initial, title:'导入计划', items:[...initial.items,{id:catalogue.records[2].id,minutes:'5',note:'新曲目'}]};
const tick=()=>new Promise(resolve=>setImmediate(resolve));
async function fixture() {
 const dom=new JSDOM(html,{url:'https://taitai2025.github.io/scores/planner/',runScripts:'outside-only'});
 const w=dom.window,d=w.document,openers=new WeakMap();
 // Model the native dialog's browser-observed focus restoration, absent in JSDOM.
 w.HTMLDialogElement.prototype.showModal=function(){openers.set(this,d.activeElement);this.setAttribute('open','');};
 w.HTMLDialogElement.prototype.close=function(){this.removeAttribute('open');openers.get(this)?.focus();this.dispatchEvent(new w.Event('close'));};
 w.fetch=async()=>({ok:true,json:async()=>catalogue});w.localStorage.setItem(KEY,JSON.stringify(initial));w.eval(source);await tick();
 async function importPreview(){
  d.getElementById('import-plan').focus();
  const input=d.getElementById('plan-file'),text=JSON.stringify(incoming);
  Object.defineProperty(input,'files',{configurable:true,value:[{size:Buffer.byteLength(text),text:async()=>text}]});
  input.dispatchEvent(new w.Event('change',{bubbles:true}));await tick();
  const dialog=d.querySelector('.import-preview[open]');assert.ok(dialog);assert.equal(d.activeElement.textContent,'合并到当前清单');return dialog;
 }
 return {dom,w,d,importPreview};
}
test('Escape restores the import button without changing the plan, including repeated opening',async()=>{
 const s=await fixture();
 try{
  const before=s.w.localStorage.getItem(KEY);
  for(let i=0;i<3;i++){
   const dialog=await s.importPreview(),allowed=dialog.dispatchEvent(new s.w.Event('cancel',{cancelable:true}));
   if(allowed&&dialog.isConnected)dialog.close();
   assert.equal(s.d.querySelector('.import-preview'),null);
   assert.equal(s.d.activeElement,s.d.getElementById('import-plan'));
   assert.equal(s.w.localStorage.getItem(KEY),before);
  }
 }finally{s.dom.window.close();}
});
for(const action of ['取消','合并到当前清单','替换当前清单']){
 test(action+': close restores focus and retains existing import semantics',async()=>{
  const s=await fixture();
  try{
   const before=s.w.localStorage.getItem(KEY),dialog=await s.importPreview();
   [...dialog.querySelectorAll('button')].find(b=>b.textContent===action).click();
   assert.equal(s.d.querySelector('.import-preview'),null);assert.equal(s.d.activeElement,s.d.getElementById('import-plan'));
   const saved=JSON.parse(s.w.localStorage.getItem(KEY));
   if(action==='取消')assert.equal(s.w.localStorage.getItem(KEY),before);
   if(action==='合并到当前清单'){assert.equal(saved.title,initial.title);assert.equal(saved.items.length,3);}
   if(action==='替换当前清单'){assert.equal(saved.title,incoming.title);assert.equal(saved.items.length,3);}
  }finally{s.dom.window.close();}
 });
}
