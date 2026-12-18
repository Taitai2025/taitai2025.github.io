import {$,el,btn,modal,close,toast,confirmAction,label,options,copy,download,time} from './ui.js?v=20261218w11';
import {categories,asText,report,roles,describe,fresh,count} from './records.js?v=20261218w11';
import {uid} from './vault.js?v=20261218w11';
export function comments(api){
 const s=api.state,rows=api.rows;
 let receiving=false,conflictMessage='';
 const sameNote=(a,b)=>a.id===b.id&&a.time===b.time&&a.category===b.category&&a.text===b.text&&a.source===b.source;
 const name=r=>r.name.trim()||'未署名 · '+r.id.slice(0,5);
 function edit(i,existing=null,art=false){
  const wav=api.mode()==='film'&&!art?api.noteAudio():null;
  api.pause();
  let at=existing?.time??(art?0:(wav?.at??api.position()));
  at=Math.min(rows.get(i).duration,Math.max(0,Number(at.toFixed(6))));
  const field=el('textarea'),cat=el('select');
  field.id='noteText';field.maxLength=1000;field.placeholder=art?'例如希望用哪张照片、怎样调整署名或排版':'描述需要复听或复看的位置，也可以写想保留的细节';
  field.value=existing?.text||'';
  options(cat,categories.map(c=>[c,c]));
  cat.value=existing?.category||(art?'选稿与设计':categories[0]);
  const source=existing?.source||(art?'选稿':wav?'WAV':({uhd:'4K',film:'1080p',lite:'540p'}[$('quality').value]||'视频'));
  const when=el('p',i+' · '+rows.get(i).title+'　'+(source==='选稿'?'选稿':time(at,true)+' · '+source),'hint');
  function commit(play){
   if(!field.value.trim()){field.focus();toast('请填写意见');return}
   const t=api.entry(i,true);
   const n={time:at,source,id:existing?.id||uid(),category:cat.value,text:field.value.trim()};
   const pos=t.notes.findIndex(k=>k.id===n.id);
   if(existing&&(pos<0||!sameNote(t.notes[pos],existing))){
     n.id=uid();t.notes.push(n);
     s.onShared?.('另一页也改动过这条意见，本页修改已另存为新意见，请在回执中核对。');
   }else if(pos>=0)t.notes[pos]=n;else t.notes.push(n);
   t.notes.sort((a,b)=>a.time-b.time);
   close();api.update();renderNotes();if(api.mode()==='book')render();
   if(play&&api.mode()==='film'){if(wav)wav.resume();else api.play()}
   toast('已加入本机回执');
  }
  field.addEventListener('keydown',e=>{
    if((e.ctrlKey||e.metaKey)&&e.key==='Enter'&&!e.isComposing){e.preventDefault();commit(api.mode()==='film')}
  });
  const bs=[btn('取消','soft',close),btn('保存','primary',()=>commit(false))];
  if(!art&&api.mode()==='film')bs.push(btn('保存并继续','primary',()=>commit(true)));
  modal(existing?'修改意见':art?'选稿意见':'记录意见',[when,label('类别',cat),label('具体意见',field),el('p',art?'本条将归在当前节目下。':api.mode()==='film'?'此时刻已锁定。Ctrl + Enter 保存并继续播放。':'修改文字不会改变时间码。','help')],bs,field);
 }
 function note(i,n,own){
  const part=el('div',null,'line'),top=el('div',null,'noteHead');
  top.append(btn(n.source==='选稿'?'看图':time(n.time,true),'time',()=>{
   const t=Math.max(0,n.time-1.5);
   if(n.source==='选稿')api.change(i,'art');
   else if(n.source==='WAV')api.jumpAudio(i,t);
   else api.jump(i,t);
  }),el('b',n.category));
  if(n.source&&n.source!=='选稿')top.append(el('span',n.source));
  if(own)top.append(btn('编辑','link',()=>edit(i,n)),btn('删除','link danger',()=>{
   confirmAction('删除这条意见？',n.text,()=>{
    const t=api.entry(i,true);
     if(t.notes.some(x=>x.id===n.id&&!sameNote(x,n))){toast('另一页已修改该意见，请重新核对后再删除');renderNotes();render();return}
     t.notes=t.notes.filter(x=>x.id!==n.id);api.update();renderNotes();render();
   },'删除');
  }));
  part.append(top,el('p',n.text));
  return part;
 }
 function renderNotes(){
  const id=api.current().id,n=api.entry(id).notes;
  $('notes').replaceChildren(...(n.length?n.map(v=>note(id,v,true)):[el('p','播放时点「记意见」即可记下时间。点已保存的时间可从稍早处回看。','empty')]));
 }
 function list(r,own){
  const out=[];
  for(const [i,row] of rows){
   const t=r.items[i];
   if(!t||(!t.votes.some(Boolean)&&!t.notes.length))continue;
   const card=el('div',null,'record'),head=el('div',null,'bundleHead');
   head.append(el('b',i+'　'+row.title),btn('看图','link',()=>api.change(i,'art')),btn('审片','link',()=>api.change(i,'film')));
   card.append(head);
   if(t.votes.some(Boolean))card.append(el('p',describe(t,row),'voteText'));
   for(const n of t.notes)card.append(note(i,n,own));
   out.push(card);
  }
  return out;
 }
 function render(){
  $('mine').setAttribute('aria-pressed',String(!receiving));$('theirs').setAttribute('aria-pressed',String(receiving));
  $('mineView').hidden=receiving;$('theirView').hidden=!receiving;
  if(!receiving){
    $('who').value=s.me.name;
    const has=!!count(s.me);
    for(const id of ['copyReceipt','download','plain'])$(id).disabled=!has;
    $('summary').replaceChildren(...(has?list(s.me,true):[el('p','还没有意见。去选一张封面，或在播放时记下第一条意见。','empty')]));
    return;
  }
  $('theirs').textContent='收到的'+(s.inbox.length?' · '+s.inbox.length:'');
  $('csv').disabled=$('backupInbox').disabled=!s.inbox.length;
  $('inboxState').textContent=s.inboxMessage||'';
  $('inboxState').classList.toggle('danger',!s.inboxReady());
  const inbox=$('inbox');
  inbox.replaceChildren();
  if(!s.inbox.length){inbox.append(el('p','等待导入。可以一次选择多份回执。','empty'));return}
  const head=el('div',null,'row');
  head.append(el('h2','选稿合计'),btn('清空收到的回执','link danger',()=>{
   const remove=s.inbox.slice();
   confirmAction('清空已核对的 '+remove.length+' 份收件？','请先点「备份收到的回执」，在其他设备确认能从 .winter 恢复。CSV 只能查看，无法导回。清空收件不影响你填写的内容。',()=>{s.editInbox({remove});render()},'清空');
  }));
  inbox.append(head,el('p','同一编号只计最新整份。换设备或另开独立回执后，请核对署名和节目，防止重复计票。','hint'));
  if(conflictMessage)inbox.append(el('p',conflictMessage,'danger'));
  const byId=new Map();
  for(const r of s.inbox)for(const [i,item]of Object.entries(r.items))for(const n of item.notes){
    const key=i+'/'+n.id;if(!byId.has(key))byId.set(key,new Set());
    byId.get(key).add(r.id);
  }
  const linked=Array.from(new Set(Array.from(byId.values()).filter(ids=>ids.size>1).flatMap(ids=>[...ids])));
  if(linked.length)inbox.append(el('p','不同回执含相同意见编号，可能重复交回。请在「逐份查看」核对 '+linked.map(id=>id.slice(0,8)).join('、')+'。暂按各份计入。移除前请先备份。','danger'));
  for(const [i,row] of rows){
    const a=s.inbox.map(r=>r.items[i]).filter(Boolean);
    if(!a.length)continue;
    const d=el('div',null,'record'),top=el('div',null,'bundleHead');
    top.append(el('b',i+'　'+row.title),el('span',a.length+' 份 · '+a.reduce((x,t)=>x+t.notes.length,0)+' 条意见'),btn('审片','link',()=>api.change(i,'film')));
    d.append(top);
    row.parts.forEach((g,j)=>{
     const counts=g.map(e=>[e.code,a.filter(t=>t.votes[j]===e.code).length]).filter(x=>x[1]);
     if(counts.length)d.append(el('p',roles[j]+'　'+counts.map(x=>x[0]+' × '+x[1]).join('　'),'voteText'));
    });
    const entries=s.inbox.flatMap(r=>(r.items[i]?.notes||[]).map(n=>({by:name(r),n}))).sort((a,b)=>a.n.time-b.n.time);
    for(const x of entries){
     const m=note(i,x.n,false);m.querySelector('.noteHead').append(el('span',x.by));d.append(m);
    }
    inbox.append(d);
  }
  inbox.append(el('h2','逐份查看'));
  for(const r of s.inbox){
   const box=el('details',null,'bundle');
   box.append(el('summary',name(r)+'　编号 '+r.id.slice(0,8)+'　'+new Date(r.at).toLocaleString('zh-CN')+' · '+count(r)+' 项'),...list(r,false),btn('移除此份回执','link danger',()=>{
     confirmAction('移除此份回执？',name(r),()=>{s.editInbox({remove:[r]});render()},'移除');
   }));inbox.append(box);
  }
 }
 function toInbox(){receiving=true;api.change(api.current().id,'book');render()}
 s.inboxChanged=()=>{
   if(api.mode()==='book'&&receiving)render();
 };
 async function install(records,confirmed=null){
  // Keeping an ID while changing the name can be a correction or a shared browser.
  const named=new Map(s.inbox.map(r=>[r.id,r])),changes=new Map();
  for(const r of records){
   const prev=named.get(r.id);
   if(prev&&prev.name.trim()!==r.name.trim()){
    changes.set(r.id,{older:prev,submitted:r});
   }
   if(!prev||prev.at<r.at)named.set(r.id,r);
  }
  if(changes.size){
   const sample=[...changes.values()].slice(0,4).map(({older,submitted})=>older.id.slice(0,8)+'　'+(older.name.trim()||'未署名')+' / '+(submitted.name.trim()||'未署名')).join('、');
   const stamp=JSON.stringify([...changes.values()].map(({older,submitted})=>[older.id,older.at,older.name,submitted.at,submitted.name]));
   if(stamp!==confirmed){
    confirmAction('同一编号出现不同署名',sample+'。共 '+changes.size+' 个编号。确定是同一人改署名时，才按时间保留较新整份。如果是两位团员共用设备，请取消本次导入，保留原件，请后一位清空个人记录后另交新回执。',()=>install(records,stamp),'确认同一人并合并');return;
   }
  }
  const latest=new Map(s.inbox.map(r=>[r.id,r])),conflicts=new Set();
  let skipped=0;
  for(const r of records){
    const prev=latest.get(r.id);
    if(!prev||prev.at<r.at)latest.set(r.id,r);
    else{
      if(prev.at===r.at&&(prev.name!==r.name||JSON.stringify(prev.items)!==JSON.stringify(r.items)))conflicts.add(r.id.slice(0,8));
      skipped++;
    }
  }
  conflictMessage=conflicts.size?'编号 '+[...conflicts].join('、')+' 有同一时间的不同版本。相同时间保留先收到的版本。请先保留原文件和备份，核对后再决定是否移除并单独导入。':'';
  const saved=s.editInbox({add:records});
  toInbox();
  if(await saved)toast('已保存 '+s.inbox.length+' 份回执'+(skipped?'，跳过旧版或重复回执 '+skipped+' 份':''));
  else toast(s.inboxMessage||'收件未保存，请先备份并保留原始文件或链接');
 }
 $('backupInbox').onclick=async()=>{
   try{
     const b=await s.exportCollection();
     download('收到的回执-'+new Date().toISOString().slice(0,10)+'.winter',b);
     toast('已生成加密备份。可从「导入回执文件」恢复，请私下保管。');
   }catch{toast('备份未完成。请导出明细 CSV，并保留原始回执。')}
 };
 async function incoming(str,fromPaste=false){
  try{
   const r=await s.read(str);
   confirmAction('收到一份加密回执',name(r)+' 交回 '+count(r)+' 项。确认后将加密保存在这台设备的收件箱，较新的同编号回执会更新旧版。',()=>install([r]),'导入回执');
  }catch{
   if(fromPaste){pasteReceipt(str,'无法识别，请检查链接是否完整。也可以请对方发送加密回执文件。');return}
   modal('无法导入回执',[el('p','请确认链接完整且属于本次音乐会。也可以让对方发送加密回执文件。')],[btn('关闭','primary',close)])
  }
 }
 function one(i,save=false){
  const r={...s.me,items:{[i]:api.entry(i)}};
  if(!count(r)){toast('请先选稿或填写意见');return}
  const text=asText(r,rows,time);
  if(save){
   download(i+' '+rows.get(i).title+' · 我的意见.txt','\uFEFF'+text);
   toast('文字稿仅供查看，无法导入。请到「回执」交回加密链接或文件。');
  }
  else copy(text,'已复制明文，仅供查看。请到「回执」交回加密链接或文件。');
 }
 function ensure(){
  if(!count(s.me)){toast('请先选稿或填写意见');return false}return true;
 }
 $('mine').onclick=()=>{receiving=false;render()};$('theirs').onclick=()=>{receiving=true;render()};
 $('who').oninput=()=>{s.me.name=$('who').value;s.save()};
 $('download').onclick=async()=>{
  if(!ensure())return;
  try{
   const data=await s.receipt();
   download((s.separate?'音乐会独立回执-':'音乐会回执-')+s.me.id.slice(0,8)+'.winter',data);
   toast(s.separate?'这是独立回执，请私发并提醒负责人核对重复署名。':'请把回执文件私发给剪辑负责人');
  }catch{toast('生成失败，请保留本页。可复制文字让负责人手工核对。')}
 };
 $('copyReceipt').onclick=async()=>{
  if(!ensure())return;
  try{
   $('copyReceipt').disabled=true;$('copyReceipt').textContent='正在生成…';
   const url=location.origin+location.pathname.replace(/index\.html$/,'')+'#r='+await s.receipt();
   if(url.length>1850){
    confirmAction('这份回执比较长','聊天软件可能截断链接。建议改用加密回执文件。',()=>$('download').click(),'下载回执');return;
   }
   await copy(url,s.separate?'已复制独立回执链接，请私发并提醒负责人核对重复署名。':'已复制加密回执链接，请私发给剪辑负责人');
  }catch{toast('请下载加密回执。文字版仅供手工核对。')}
  finally{$('copyReceipt').textContent='复制加密回执链接';$('copyReceipt').disabled=!count(s.me)}
 };
 $('plain').onclick=()=>{if(ensure())copy(asText(s.me,rows,time),'已复制明文，无法导入。请私发加密回执链接或文件。')};
 $('clearMine').onclick=()=>{
   const {id,at}=s.me;
   confirmAction('清空我的记录？','移除本机的署名、选稿、意见和播放进度。收到的回执会保留。',async()=>{
    await s.refreshPersonal();
    if(s.me.id!==id||s.me.at!==at){toast('确认期间记录有变化，已保留。请先核对，再决定是否清空。');render();return}
    s.me=fresh();api.resetHistory();api.update();render();renderNotes();
   },'清空');
 };
 $('bring').onclick=()=>$('files').click();
 $('files').onchange=async e=>{
  let ok=[],bad=0;
  for(const f of Array.from(e.target.files)){
    try{if(f.size>4500012)throw Error();ok.push(...await s.readFile(await f.text()))}catch{bad++}
  }
  e.target.value='';
  if(!ok.length){toast('请导入 .winter 加密回执或备份。明文 TXT 和 CSV 无法导入。');return}
  confirmAction('导入 '+ok.length+' 份回执？',(bad?'另有 '+bad+' 个文件无法识别。':'')+'将加密保存在这台设备的收件箱，同一编号只保留最新版本。',()=>install(ok),'导入');
 };
 function pasteReceipt(previous='',error=''){
  const field=el('textarea');field.placeholder='在这里粘贴一份完整的加密回执链接或单份回执文本。';
  field.value=previous;field.spellcheck=false;field.autocomplete='off';
  const fields=error?[el('p',error,'danger'),field]:[field];
  modal('粘贴回执',fields,[btn('读取','primary',()=>{const val=field.value;close();incoming(val,true)})],field);
 }
 $('paste').onclick=()=>pasteReceipt();
 $('csv').onclick=()=>{
  if(!s.inbox.length)return;
  confirmAction('导出明文汇总','表格包含署名、选稿、意见和时间码。请只提供给负责本次审片的人员。',()=>download('音乐会审片与选稿汇总.csv',report(s.inbox,rows,time),'text/csv;charset=utf-8'),'导出 CSV');
 };
 return {render,edit,renderNotes,incoming,one,mine:()=>{receiving=false;api.change(api.current().id,'book')}};
}
