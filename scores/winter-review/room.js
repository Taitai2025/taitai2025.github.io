import {unlock} from './vault.js?v=20261218w11';
import {Film} from './film.js?v=20261218w11';
import {storeFor,empty,count} from './records.js?v=20261218w11';
import {coverage} from './coverage.js?v=20261218w11';
import {gallery} from './gallery.js?v=20261218w11';
import {comments} from './comments.js?v=20261218w11';
import {files} from './files.js?v=20261218w11';
import {$,el,btn,options,time,toast,copy,guide,confirmAction} from './ui.js?v=20261218w11';
const entrance=$('gateForm'),input=$('pass'),hint=$('gateHint');
if(window.top!==window.self){document.body.replaceChildren();throw Error('请直接打开审片室链接')}
// Keep the winter print self-contained. Key divisions follow the A0–C8 keyboard.
function addShape(parent,tag,attrs){
 const node=document.createElementNS('http://www.w3.org/2000/svg',tag);
 for(const [name,value] of Object.entries(attrs))node.setAttribute(name,String(value));
 $(parent).append(node);
}
for(let j=1;j<52;j++){
 addShape('keys','rect',{x:j-.045,y:0,width:.09,height:59});
 if([0,2,3,5,6].includes((j-1)%7))addShape('keys','rect',{x:j-.30,y:0,width:.60,height:37});
}
let seed=1212;
function random(){seed=seed*16807%2147483647;return seed/2147483647}
for(let j=0;j<490;j++){
 const x=random()*1000,y=random()*906;
 if((x<545&&y<300)||Math.hypot(x-726,y-367)<139)continue;
 addShape(y<399?'stars':'snow','circle',{cx:x.toFixed(1),cy:y.toFixed(1),r:(.45+2.45*random()**4).toFixed(2),opacity:(.24+random()*.71).toFixed(2)});
}
const appHome=location.origin+location.pathname;
let fragment=new URLSearchParams(location.hash.slice(1)),handleFragment=null;
window.addEventListener('hashchange',()=>{
 const next=new URLSearchParams(location.hash.slice(1));
 if(next.has('r'))history.replaceState(null,'',location.pathname);
 if(handleFragment){handleFragment(next);return}
 fragment=next;
 hint.textContent=next.has('r')?'你收到了一份加密回执，进入后可以确认导入。':'';
});
if(fragment.has('r')){
 hint.textContent='你收到了一份加密回执，进入后可以确认导入。';
 history.replaceState(null,'',location.pathname);
}
$('showPass').onclick=()=>{
 const show=input.type==='password';
 input.type=show?'text':'password';$('showPass').textContent=show?'隐藏':'显示';
 $('showPass').setAttribute('aria-pressed',String(show));input.focus();
};
entrance.addEventListener('submit',async e=>{
 e.preventDefault();if($('enter').disabled||!input.value)return;
 $('enter').disabled=true;hint.textContent='正在本机解密…';
 try{
  const p=input.value;input.value='';input.type='password';$('showPass').textContent='显示';$('showPass').setAttribute('aria-pressed','false');
  const room=await unlock(p);
  await mount(room);
 }catch(e){
  hint.textContent=e.name==='Error'&&e.message.length<75?e.message:'无法打开审片室，请刷新重试或换用系统浏览器。';
  $('enter').disabled=false;input.focus();
 }
});
if(!fragment.has('r'))hint.textContent='';
input.disabled=false;$('enter').disabled=false;$('showPass').disabled=false;
async function mount(room){
 const rows=new Map(room.rows.map(r=>[r.id,r]));
 const v=$('film'),modes=['film','art','book','index'];
 const state=await storeFor(room,rows,(s,warn=false)=>{
   $('saved').textContent=s;$('saveWarn').hidden=!warn;
   if(warn)$('saveWarn').textContent=s;
 });
 const ids=[...rows.keys()],buttons=new Map();
 let current=rows.get(fragment.get('p'))||rows.get('V01')||room.rows[0],mode='';
 let draftTarget=readTime(fragment,current);
 let quality=navigator.connection?.saveData||['2g','slow-2g','3g'].includes(navigator.connection?.effectiveType)?'lite':'film';
 let film=null,loop=-1,chapter=-1,disposed=false,lastMode='film',initial=draftTarget??0;
 const entry=(i,create=false)=>{
  if(state.me.items[i])return state.me.items[i];
  const obj=empty();if(create)state.me.items[i]=obj;
  return obj;
 };
 function position(){return film?(film.pending??v.currentTime):(initial||0)}
 const api={state,rows,entry,current:()=>current,mode:()=>mode,change,jump,position,update,play:()=>play(),pause:()=>{film?.pauseIntent();ledger.userPause()},jumpAudio:(i,t)=>{
  if(i!==current.id||mode!=='film')change(i,'film');
  fx.listenAt(t);
  $('listenWav').scrollIntoView({block:'center'});
 },noteAudio:()=>fx.pauseForNote(),original:f=>fx.get(f,false,true),resetHistory:()=>{stop();fx.pause();initial=0;state.progress={};state.history={};setup()}};
 const art=gallery(api),notes=comments(api),fx=files(api),ledger=coverage(api);
 state.onShared=detail=>{
  if(disposed)return;
  $('sharedDraft').textContent=detail;$('sharedDraft').hidden=false;
  badges();art.showVote();notes.renderNotes();
  if(mode==='book')notes.render();
 };

 const isSmall=()=>window.matchMedia('(max-width:880px)').matches;
 function menu(open){
  document.body.classList.toggle('drawer',open);
  $('shade').hidden=!open;$('contents').setAttribute('aria-expanded',String(open));
  document.querySelector('.desk').inert=open;
  document.querySelector('.mast').inert=open;
  if(open){
   api.pause();fx.pause();
   $('catClose').focus();buttons.get(current.id)?.scrollIntoView({block:'nearest'});
  }
 }
 const list=$('list'),search=$('find');
 const mainIds=ids.filter(k=>/^V\d\d$/.test(k)).sort();
 const pieces=ids.filter(k=>/^V\d\d[a-z]$/.test(k)).sort();
 const groups=[
  ['上半场',mainIds.filter(k=>k<='V10')],
  ['下半场',mainIds.filter(k=>k>'V10'&&k<='V17')],
  ['返场',mainIds.filter(k=>k>'V17')],
  ['分曲',pieces],
  ['全场与高光',ids.filter(k=>!mainIds.includes(k)&&!pieces.includes(k))]
 ];
 const suite=k=>pieces.filter(id=>id.startsWith(k.slice(0,3)));
 const sequenceFor=k=>mainIds.includes(k)?mainIds:pieces.includes(k)?suite(k):[];
 const compact=s=>String(s||'').normalize('NFKC').toLowerCase().replace(/[\s·《》、，,。•・]/g,'');
 const searchable=new Map(room.rows.map(r=>[r.id,[
   r.id,r.title,r.credit,r.authors,r.alternate,
   pieces.includes(r.id)?rows.get(r.id.slice(0,3))?.title:'',
   ...(mainIds.includes(r.id)?r.marks.map(m=>m[1]):[])
 ].map(compact).join('|')]));
 let group='',returnToIndex=false,indexScroll=0;
 const filterButtons=['',...groups.map(([label])=>label)].map(label=>{
  const b=btn(label||'全部','filter',()=>{group=label;catalogue()});
  b.dataset.group=label;return b;
 });
 $('filters').replaceChildren(...filterButtons);
 function resetFind(){
  group='';search.value='';catalogue();search.focus();
 }
 $('showAll').onclick=resetFind;
 function catalogue(){
  const keys=search.value.trim().split(/\s+/).map(compact).filter(Boolean);
  for(const b of filterButtons)b.setAttribute('aria-pressed',String(group===b.dataset.group));
  buttons.clear();list.replaceChildren();
  $('showAll').hidden=!keys.length&&!group;
  for(const [label,set] of groups){
   if(group&&label!==group)continue;
   const matches=set.filter(k=>keys.every(query=>searchable.get(k).includes(query)));
   if(!matches.length)continue;
   const head=el('h3',label);
   head.append(el('span',String(matches.length)));
   list.append(head);
   for(const k of matches){
    const r=rows.get(k);
    const card=el('article',null,'track');
    const b=btn('','item',()=>{menu(false);change(k,mode==='art'||(mode==='book'&&lastMode==='art')?'art':'film')});
    const pic=el('img');pic.alt='';pic.loading='lazy';pic.decoding='async';
    if(r.poster)pic.src='data:image/webp;base64,'+r.poster;
    const text=el('span',null,'caption');
    text.append(el('small'),el('b',r.title),el('span',r.credit||'','byline'));
    if(pieces.includes(k))text.append(el('span','分曲 · '+rows.get(k.slice(0,3))?.title,'suiteName'));
    const pick=btn('选稿','direct',()=>{menu(false);change(k,'art')});
    pick.dataset.pick=k;pick.setAttribute('aria-label',r.title+' · 选稿');
    b.dataset.track=k;b.append(pic,text,el('span','审片 →','directAction'));
    card.append(b,pick);list.append(card);buttons.set(k,b);
   }
  }
  $('matches').textContent=keys.length||group?'找到 '+buttons.size+' 项':'共 '+rows.size+' 项';
  if(!buttons.size){
    const blank=el('div',null,'empty');
    blank.append(el('p','没有找到节目。试试姓名中的一两个字，或直接输入节目编号。'),btn('查看全部节目','link',resetFind));
    list.append(blank);
  }
  list.scrollTop=0;
  badges();
 }
 function badges(){
  const n=count(state.me);
  $('homeBadge').textContent=$('nBadge').textContent=n?String(n):'';
  for(const [i,b] of buttons){
   const r=rows.get(i),d=entry(i);
   const votes=d.votes.filter(Boolean).length;
   b.setAttribute('aria-current',String(mode!=='index'&&current.id===i));
   b.querySelector('small').textContent=i+' · '+time(r.duration)+(votes?' · 已选 '+votes+'/'+r.parts.length:'')+(d.notes.length?' · '+d.notes.length+' 条':'')+(r.unconfirmed?' · 待核':'');
  }
 }
 function displayInfo(row){
  $('credit').textContent=row.credit||'';
  $('unconfirmed').textContent=row.unconfirmed?'待核　'+row.unconfirmed:'';
  $('unconfirmed').hidden=!row.unconfirmed;
  const info=$('detailsText');
  info.replaceChildren();
  for(const [title,value] of [['创作署名',row.authors],['其他题名',row.alternate],['片中说明',row.note]]){
   if(!value)continue;
   const p=el('p');p.append(el('b',title),document.createTextNode(value));info.append(p);
  }
  $('programDetails').hidden=!info.childElementCount;
  $('programDetails').open=row.id==='V18';
  const related=$('related'),set=suite(row.id);
  related.replaceChildren();related.hidden=!set.length;
  if(set.length){
   related.append(el('span','同组'));
   for(const k of [row.id.slice(0,3),...set]){
    if(!rows.has(k))continue;
    const b=btn(k===row.id.slice(0,3)?'完整节目':rows.get(k).title,'link',()=>change(k,mode));
    b.dataset.related=k;b.disabled=k===row.id;related.append(b);
   }
  }
  $('sequence').disabled=!sequenceFor(row.id).length;
  $('sequence').parentElement.hidden=$('sequence').disabled;
  $('sequenceLabel').textContent=pieces.includes(row.id)?'本组分曲顺播':'按节目顺播';
 }
 function update(){state.save();badges()}
 function report(msg,type){
  if(disposed)return;
  $('load').hidden=!msg;$('load').classList.toggle('bad',type==='bad');
     const ready=type==='bad'&&film&&!film.T&&film.url;
   const byPiece=type==='bad'&&film&&!film.T&&current.id==='ALL'&&rows.has('V01');
   $('readyCopy').hidden=!ready;
   $('startSet').hidden=!byPiece;
   if(ready)msg='此浏览器无法直接播放。可以保存已载入的流畅版，用设备播放器打开，无需重复下载。';
   if(byPiece)msg='此浏览器不支持分段播放全场。可以按节目顺播至返场，或用新版系统浏览器打开全场。';
   $('streamMsg').textContent=msg;$('retry').hidden=type!=='bad'&&type!=='cancelled';$('cancelStream').hidden=type!=='busy';
 }
 function stop(){
   ledger.reset();film?.close();film=null;report('');
 }
 function launch(at=0,run=true){
  stop();
  if(!current.film){report('此节目暂未载入。','bad');return}
  initial=at;
  $('launch').hidden=true;$('fromStart').hidden=at===0;
  ledger.init(current);
  const player=new Film(v,current,quality,(msg,kind)=>{if(film===player)report(msg,kind)});
  film=player;
  if(player.quality!==quality){
   quality=player.quality;$('quality').value=quality;
   toast('此设备将使用'+$('quality').selectedOptions[0].textContent+'播放');
  }
  player.start(at,run).catch(e=>player.fail(e));
 }
 function play(){
  if(!film||film.broken)launch(position(),true);
  else film.play();
 }
 function seek(t,run=true){
   t=Math.max(0,Math.min(current.duration-.05,t));
   if(!film||film.broken)launch(t,run);else film.seek(t,run);
 }
 function jump(i,t){
  if(i!==current.id||mode!=='film')change(i,'film');
  loop=-1;paintLoop();seek(t,true);
  $('stage').scrollIntoView({block:'center'});
 }
 function timeDisplay(){
  let t=position();
  $('time').textContent=time(t);$('fromStart').hidden=t<2;
  if(loop>=0&&t>=(current.marks[loop+1]?.[0]??current.duration)-.04&&film&&!v.seeking&&!v.paused){
    film.seek(current.marks[loop][0],true);return;
  }
  let c=0;
  for(let j=1;j<current.marks.length;j++){if(t>=current.marks[j][0])c=j;else break}
  if(c!==chapter){
    chapter=c;
    [...$('chapters').children].forEach((b,j)=>{b.classList.toggle('current',c===j);b.setAttribute('aria-current',String(c===j))});
  }
 }
 function paintLoop(){
  $('loop').textContent=loop>=0?'取消循环 · '+current.marks[loop][1]:'循环本章';
  $('loop').setAttribute('aria-pressed',String(loop>=0));
 }
 function setup(){
  const r=current;
  if(!r.frames)r.frames=Math.round(r.duration*25);
  chapter=-1;loop=-1;paintLoop();
  $('chapters').replaceChildren(...r.marks.map(([t,title],j)=>{
    const b=btn('',null,()=>{if(loop>=0){loop=j;paintLoop()}seek(t,true);$('stage').scrollIntoView({block:'center'})});
    b.append(el('span',time(t)),document.createTextNode(title));return b;
  }));
  options($('quality'),[['film','高清 1080p'],['lite','流畅 540p']].filter(([q])=>r[q]));
  if(!r[quality])quality='film';
  if(quality==='film'&&r.lite&&![window.MediaSource,window.ManagedMediaSource].some(C=>C?.isTypeSupported?.(r.film?.mime))){
   quality='lite';
   const full=$('quality').querySelector('[value="film"]');
   if(full)full.disabled=true;
  }
  $('quality').value=quality;
  $('end').textContent=time(r.duration);$('launch').hidden=false;
  $('poster').src='data:image/webp;base64,'+(r.stage||r.poster);
  $('launchText').textContent=initial>=2?'从 '+time(initial)+' 继续':'开始播放';
  $('viewed').textContent='';ledger.init(r);timeDisplay();notes.renderNotes();fx.update();
 }
 function change(i,nextMode,first=false){
  if(disposed||!rows.has(i)||!modes.includes(nextMode))return;
  const changeItem=i!==current.id;
  if(!first&&mode===nextMode&&!changeItem){
    if(mode==='book')notes.render();
    return;
  }
  if(mode==='film'&&nextMode!=='film'){
   api.pause();fx.pause();ledger.cut();ledger.flush();
   if(film&&!film.T&&!film.ready){
    const resume=position();stop();initial=resume;setup();
   }
  }
  if(changeItem){stop();fx.pause();art.leave()}
  if(mode==='art'&&(changeItem||nextMode!=='art'))art.leave();
  if(mode==='index'&&nextMode!=='index')indexScroll=window.scrollY;
  if(nextMode==='book'&&mode!=='book')returnToIndex=mode==='index';
  current=rows.get(i);mode=nextMode;
  if(mode==='art'||mode==='film')lastMode=mode;
  $('app').classList.toggle('indexMode',mode==='index');
  $('copyRoom').textContent=mode==='index'?'复制入口':'复制链接';
  if(changeItem||first){
   const t=state.progress[i]||0;
   initial=(first&&draftTarget!==null)?draftTarget:(t>4&&t<current.duration-3?t:0);
   $('num').textContent=i;$('title').textContent=current.title;
   displayInfo(current);
   setup();
  }
  for(const b of document.querySelectorAll('[data-mode]'))b.setAttribute('aria-pressed',String(b.dataset.mode===mode));
  $('goOther').textContent=mode==='film'?'去选稿 →':'看视频 →';
  $('subject').hidden=$('info').hidden=$('pager').hidden=mode==='book'||mode==='index';
  $('watch').hidden=mode!=='film';$('pick').hidden=mode!=='art';$('book').hidden=mode!=='book';
  if(mode==='art')art.show(current);
  if(mode==='book')notes.render();
  if(mode==='film')notes.renderNotes();
  badges();
  const idx=ids.indexOf(i);
  for(const [dir,key] of [[-1,'prevItem'],[1,'nextItem']]){
    const to=ids[(idx+dir+ids.length)%ids.length];
    $(key).textContent=(dir<0?'← ':'')+to+' '+rows.get(to).title+(dir>0?' →':'');
    $(key).onclick=()=>change(to,mode);
  }
  history.replaceState(null,'',mode==='index'?location.pathname:location.pathname+'#p='+i+'&mode='+mode);
  window.scrollTo(0,mode==='index'?indexScroll:0);
  if(mode!=='index'&&buttons.has(i)&&!isSmall()){
   const b=buttons.get(i);
   list.scrollTop=Math.max(0,list.scrollTop+b.getBoundingClientRect().top-list.getBoundingClientRect().top-list.clientHeight*.4);
  }
 }
 let locking=false;
 async function lock(allowLoss=false){
   if(disposed||locking)return;
   locking=true;$('lock').disabled=true;$('app').inert=true;
   api.pause();fx.pause();ledger.flush();
   // Encrypted local storage writes happen asynchronously. Recheck the
   // actual result after the last queued write, including other-tab races.
   try{
    await state.flush();
    if(!allowLoss&&state.inboxDirty()){
      confirmAction('收到的回执尚未保存','请取消，去「回执 → 收到的」备份收件，保留原文件或链接。我的回执需另行保存。直接锁定会放弃尚未保存的更改。',()=>lock(true),'放弃并锁定');
      return;
    }
    if(!allowLoss&&(!state.canSave()||!$('keep').checked)){
      confirmAction('本机记录还没有保存','请先取消，去回执页导出加密回执。直接锁定会放弃尚未保存的选择或意见。',()=>lock(true),'放弃并锁定');
      return;
    }
    disposed=true;film?.close();art.leave();fx.cancel();
    $('app').hidden=true;document.title='冬之韵 · 演奏员审片室';
    location.replace(appHome+'?lock=1');
   }finally{locking=false;$('lock').disabled=false;if(!disposed)$('app').inert=false}
 }
 function askLock(){
   const manual=!$('keep').checked||!state.canSave();
   if(state.inboxDirty()){lock();return}
   if(fx.busy()||manual){
    confirmAction('锁定并退出？',manual?'未保存的记录会丢失。请先导出回执，锁定也会中断下载。':'有文件正在下载，锁定会中断本次下载。',()=>lock(manual),'锁定');
   }else lock();
 }
 $('keep').checked=state.canSave();
 $('keep').onchange=async()=>{
  try{
   const success=await state.toggle($('keep').checked);
   if(!success)throw Error();
   toast($('keep').checked?'将加密保留在本机':'已移除本机副本，请在退出前导出');
  }catch{
   $('keep').checked=state.keeping();
   toast('设置没有更改，本机旧记录可能仍在。请核对其他窗口，先备份再重试。');
  }
 };
 $('guide').onclick=guide;
 $('lock').onclick=askLock;
 $('programHome').onclick=()=>{
   if(mode==='index'){window.scrollTo(0,0);search.focus()}else change(current.id,'index');
 };
 $('homeBook').onclick=notes.mine;
 $('copyRoom').onclick=()=>{
   if(mode==='index'){copy(appHome,'已复制审片室入口，不含访问口令');return}
   const t=fx.soundTime()??position();
   copy(appHome+'#p='+current.id+'&mode='+(mode==='book'?'film':mode)+(mode==='film'&&t>.001&&t<current.duration?'&t='+t.toFixed(6):''),'已复制当前节目链接，不含访问口令');
 };
 $('contents').onclick=()=>menu(true);$('catClose').onclick=$('shade').onclick=()=>menu(false);
 search.oninput=()=>{group='';catalogue()};
 for(const b of document.querySelectorAll('[data-mode]'))b.onclick=()=>change(current.id,b.dataset.mode);
 $('goOther').onclick=()=>change(current.id,mode==='film'?'art':'film');
 $('launch').onclick=()=>launch(initial,true);
 $('fromStart').onclick=()=>{loop=-1;paintLoop();seek(0)};
 $('retry').onclick=()=>launch(position(),true);
 $('readyCopy').onclick=()=>{
   if(!film||film.T||!film.url||!film.broken)return;
   const link=el('a');link.href=film.url;
   link.download=current.id+' '+current.title+' · 流畅审片.mp4';
   document.body.append(link);link.click();link.remove();
 };
 $('startSet').onclick=()=>{
   if(!rows.has('V01')||current.id!=='ALL')return;
   $('sequence').checked=true;quality='lite';change('V01','film');launch(0,true);
 };
 $('cancelStream').onclick=()=>{
   if(!film)return;
   const t=position();stop();initial=t;ledger.init(current);
   $('launch').hidden=false;$('launchText').textContent=t>1?'从 '+time(t)+' 继续':'开始播放';timeDisplay();
   report('已停止载入。网络较慢时可改用 540p。','cancelled');
 };
 $('quality').onchange=()=>{
   quality=$('quality').value;
   if(film)launch(position(),!v.paused||film.broken);
 };
 $('mark').onclick=()=>notes.edit(current.id);
 $('artNote').onclick=()=>notes.edit(current.id,null,true);
 $('seeAll').onclick=$('toBook').onclick=notes.mine;
 $('backNow').onclick=()=>change(current.id,returnToIndex?'index':lastMode);
 $('copyCurrent').onclick=()=>notes.one(current.id);$('saveCurrent').onclick=()=>notes.one(current.id,true);
 $('allA').onclick=()=>{entry(current.id,true).votes=current.parts.map(part=>part.find(e=>e.code==='A')?.code||'');update();art.showVote();toast('已选择本曲各栏的 A 稿')};
 $('clearArt').onclick=()=>{entry(current.id,true).votes=['','',''];update();art.showVote();toast('已取消本曲选择，保留文字意见')};
 $('loop').onclick=()=>{
   loop=loop<0?Math.max(chapter,0):-1;paintLoop();
   if(loop>=0)seek(current.marks[loop][0],true);
 };
 $('rewind').onclick=()=>seek(position()-5,!v.paused);
 $('advance').onclick=()=>seek(position()+5,!v.paused);
 v.addEventListener('play',()=>{if(mode!=='film'||disposed)api.pause()});
 v.addEventListener('timeupdate',timeDisplay);
 v.addEventListener('ended',()=>{
  if(mode!=='film'||!film)return;
  if(loop>=0){seek(current.marks[loop][0]);return}
  state.progress[current.id]=0;state.save(false);
  if(!$('sequence').checked)return;
  const order=sequenceFor(current.id),next=order[order.indexOf(current.id)+1];
  if(next){change(next,'film');launch(0,true)}
  else toast('本组已播完');
 });
 window.addEventListener('keydown',e=>{
   if(disposed||e.isComposing||e.altKey||e.metaKey||e.ctrlKey||document.querySelector('dialog[open]'))return;
   if(e.key==='Escape'&&document.body.classList.contains('drawer')){menu(false);return}
   if(/INPUT|TEXTAREA|SELECT/.test(e.target.tagName)||document.body.classList.contains('drawer'))return;
   if(mode==='film'&&e.key.toLowerCase()==='m'){e.preventDefault();notes.edit(current.id)}
   if(mode==='art'&&['ArrowLeft','ArrowRight'].includes(e.key)){
     e.preventDefault();$(e.key==='ArrowLeft'?'prevItem':'nextItem').click();
   }
 });
 window.addEventListener('resize',()=>{if(!isSmall()&&document.body.classList.contains('drawer'))menu(false)});
 window.addEventListener('pagehide',()=>{v.pause();fx.pause();ledger.flush();$('app').hidden=true});
 window.addEventListener('pageshow',e=>{if(e.persisted)location.replace(appHome+'?lock=1')});
 function readTime(f,item){
   const t=Number(f.get('t'));
   return f.has('t')&&Number.isFinite(t)&&t>=0&&t<item.duration?t:null;
 }
 let waitingFragment=null;
 async function navigate(f){
   if(disposed||locking)return;
   if($('modal').open){
     waitingFragment=f;
     return;
   }
   if($('viewer').open)$('viewer').close();
   if(document.body.classList.contains('drawer'))menu(false);
   if(f.has('r')){
     api.pause();fx.pause();
     history.replaceState(null,'',mode==='index'?location.pathname:location.pathname+'#p='+current.id+'&mode='+mode);
     await notes.incoming(f.get('r'));
     f.delete('r');
     return;
   }
   const item=rows.get(f.get('p'));
   if(!item){if(f.get('mode')==='book')change(current.id,'book');return}
   if(item.id===current.id){stop();fx.pause();art.leave()}
   draftTarget=readTime(f,item);
   change(item.id,['art','book'].includes(f.get('mode'))?f.get('mode'):'film',true);
 }
 $('modal').addEventListener('close',()=>{
   if(waitingFragment&&!$('modal').open){
     const f=waitingFragment;waitingFragment=null;queueMicrotask(()=>navigate(f));
   }
 });
 handleFragment=navigate;
 $('gate').remove();$('app').hidden=false;
 $('edition').textContent=room.edition;
 $('foot').textContent='中国科学院大学民族管弦乐团钢琴声部 · 2026 年 12 月 12 日';
 catalogue();
 const initialMode=fragment.get('mode');
 change(current.id,initialMode==='book'?'book':rows.has(fragment.get('p'))?(initialMode==='art'?'art':'film'):'index',true);
 if(fragment.get('r'))await notes.incoming(fragment.get('r'));
 fragment.delete('r');
}
