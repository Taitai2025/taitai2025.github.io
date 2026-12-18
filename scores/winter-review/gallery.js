import {read} from './vault.js?v=20261218w11';
import {roles} from './records.js?v=20261218w11';
import {$,btn,el,toast,options} from './ui.js?v=20261218w11';
export function gallery(api){
 let row,ctl,zoomCtl,urls=[],map=[],large=[],pane=0,index=0,hd=false,progress=0;
 const viewer=$('viewer'),canvas=$('canvas');
 const free=arr=>{for(const u of arr)URL.revokeObjectURL(u);arr.length=0};
 const object=(b,arr,mime)=>{let u=URL.createObjectURL(new Blob([b],{type:mime}));arr.push(u);return u};
 function leave(){
  if(viewer.open)viewer.close();
  ctl?.abort();ctl=null;
  zoomCtl?.abort();zoomCtl=null;
  free(large);free(urls);map=[];canvas.replaceChildren();row=null;
  $('artBody').replaceChildren();$('selections').replaceChildren();
 }
 function setVote(j,e){
  const p=api.entry(row.id,true);
  p.votes[j]=p.votes[j]===e.code?'':e.code;
  api.update();
  showVote();
  if(viewer.open)caption();
  toast(p.votes[j]?roles[j]+'已选 '+e.code+'，请从回执页交回':'已取消此项');
 }
 function showVote(){
  if(!row)return;
  const {votes}=api.entry(row.id);
  const count=Array.from(api.rows.keys()).filter(key=>api.entry(key).votes.filter(Boolean).length===3).length;
  $('pickCount').textContent='　已选齐 '+count+' / '+api.rows.size;
  $('artRule').textContent=row.artNote||'';$('artRule').hidden=!row.artNote;
  $('selections').replaceChildren(...roles.map((s,j)=>{
    const b=btn(s+' '+(votes[j]||'未选'),votes[j]?'chosen':'',()=>{const p=$('role-'+j);if(p)p.scrollIntoView({block:'start'})});
    b.setAttribute('aria-label',s+' '+(votes[j]||'未选')+'，定位到此项');
    return b;
  }));
  for(const b of document.querySelectorAll('[data-option]')){
   const yes=b.dataset.option===votes[Number(b.dataset.part)];
   b.className=yes?'primary':'soft';b.textContent=yes?'✓ 已选':'选此稿';
   b.setAttribute('aria-pressed',String(yes));b.closest('.option').classList.toggle('selected',yes);
  }
 }
 function caption(){
  const e=row.parts[pane][index],n=$('compare').value;
  $('artTitle').textContent=row.id+' · '+roles[pane]+' '+e.code+'　'+e.style;
  $('rawImage').disabled=!e.file;
  const active=api.entry(row.id).votes[pane];
  function choice(id,entry){
   const button=$(id);button.hidden=!entry;
   if(!entry)return;
   const picked=active===entry.code;
   button.setAttribute('aria-pressed',String(picked));
   button.setAttribute('aria-label',(picked?'取消':'选择')+roles[pane]+' '+entry.code);
   button.textContent=(picked?'取消 ':'选 ')+entry.code;
   button.onclick=()=>setVote(pane,entry);
  }
  choice('vote',e);
  const other=n!==''&&Number(n)!==index?row.parts[pane][Number(n)]:null;
  choice('voteOther',other);
  $('rawImage').dataset.label=other?'存 '+e.code+' 原图':'存原图';
  if(!$('rawImage').dataset.working)$('rawImage').textContent=$('rawImage').dataset.label;
  $('rawImage').title='保存'+roles[pane]+' '+e.code+' 的原图。点另一张图可交换顺序。';
  $('full').textContent=hd?'返回预览':'看原图';
  $('full').disabled=!e.hi||!!progress;
  $('zoom').textContent=canvas.classList.contains('zoom')?'适应窗口':'放大';
  if(n!==''&&Number(n)===index)$('compare').value='';
 }
 function view(){
  zoomCtl?.abort();zoomCtl=new AbortController();
  const {signal}=zoomCtl;
  progress=0;free(large);canvas.replaceChildren();canvas.classList.remove('zoom');
  const chosen=$('compare').value;
  options($('compare'),[['','单张'],...row.parts[pane].map((e,i)=>[String(i),e.code+' · '+e.style]).filter(([v])=>Number(v)!==index)]);
  if(chosen!==''&&Number(chosen)!==index)$('compare').value=chosen;
  const inds=[index];if($('compare').value!=='')inds.push(Number($('compare').value));
  function panel(n){
   const fig=el('figure'),img=el('img'),e=row.parts[pane][n],tag=el('figcaption',e.code+' · '+e.style);
   const src=map[pane][n],swap=n===index?'':' · 点图换位';
   tag.textContent+=swap;
   img.title=n===index?'点击放大或缩小':'点击交换两张图的位置';
   img.src=src;img.alt=row.title+' '+roles[pane]+e.code+' '+e.style;
   img.onclick=()=>{if(inds.length>1&&n!==index){
      const old=index;index=n;$('compare').replaceChildren(new Option('',String(old),true,true));view();
     }else toggleZoom()};
   fig.append(img,tag);canvas.append(fig);
   if(!hd||!e.hi)return;
   progress++;
   tag.textContent=e.code+' · 原图载入中…';
   read(e.hi,signal).then(b=>{
     if(signal.aborted)return;
     const url=object(b,large,'image/jpeg');
     img.onload=()=>{if(img.naturalWidth===1920)tag.textContent=e.code+' · '+e.style+' · 1080p'+swap};
     img.src=url;
   }).catch(()=>{if(!signal.aborted)tag.textContent=e.code+' · 原图载入失败，显示预览'}).finally(()=>{
    if(!signal.aborted){progress--;caption()}
   });
  }
  inds.forEach(panel);caption();
 }
 function toggleZoom(){
  const active=canvas.classList.toggle('zoom');
  caption();
  if(active)requestAnimationFrame(()=>{for(const fig of canvas.children){
   fig.scrollLeft=(fig.scrollWidth-fig.clientWidth)/2;fig.scrollTop=(fig.scrollHeight-fig.clientHeight)/2;
  }});
 }
 function step(dir){
  const n=row.parts[pane].length;index=(index+dir+n)%n;view();
 }
 function open(j,n){
  pane=j;index=n;hd=false;
  $('compare').value='';viewer.showModal();view();
 }
 $('rawImage').onclick=()=>api.original(row.parts[pane][index].file);
 $('exitView').onclick=()=>viewer.close();
 $('full').onclick=()=>{hd=!hd;view()};
 $('zoom').onclick=toggleZoom;
 $('compare').onchange=view;

 $('prevArt').onclick=()=>step(-1);$('nextArt').onclick=()=>step(1);
 viewer.addEventListener('keydown',e=>{
  if(e.target instanceof HTMLSelectElement)return;
  if(e.key==='ArrowLeft'||e.key==='ArrowRight'){e.preventDefault();step(e.key==='ArrowLeft'?-1:1)}
 });
 viewer.addEventListener('close',()=>{zoomCtl?.abort();free(large);canvas.replaceChildren()});
 async function show(item){
  if(row===item&&map.length){showVote();return}
  leave();row=item;showVote();
  ctl=new AbortController();
  const signal=ctl.signal,body=$('artBody');
  const message=el('p','正在解密本节目图稿…','empty');
  body.replaceChildren(message);
  try{
   const data=await read(item.preview,signal,n=>message.textContent='正在重试图稿载入 · '+n+'/2');
   if(signal.aborted)return;
   body.replaceChildren();
   map=item.parts.map((group,j)=>{
    const sec=el('section',null,'artSection'),title=el('h2',roles[j]),grid=el('div',null,'options');
    title.append(el('span',group.length+' 稿'));
    sec.id='role-'+j;sec.append(title,grid);body.append(sec);
    return group.map((e,n)=>{
     const [a,len]=e.p;
     if(a<0||len<=0||a+len>data.length)throw Error('不完整的图片');
     const url=object(data.subarray(a,a+len),urls,'image/jpeg');
     const card=el('article',null,'option'),big=btn('','artImg',()=>open(j,n));
     const img=el('img');img.src=url;img.width=1600;img.height=900;img.removeAttribute('height');
     img.alt=item.title+' '+roles[j]+' '+e.code+' '+e.style;
     big.setAttribute('aria-label','放大 '+img.alt);big.append(img);
     const cap=el('div',null,'cap'),pick=btn('','soft',()=>setVote(j,e));
     pick.dataset.option=e.code;pick.dataset.part=String(j);pick.setAttribute('aria-label','选择或取消'+roles[j]+' '+e.code);
     cap.append(el('b',e.code),el('span',e.style),pick);card.append(big,cap);grid.append(card);
     return url;
    });
   });
   showVote();
  }catch(e){
   if(signal.aborted)return;
   map=[];free(urls);
   body.replaceChildren(el('p','图稿暂时无法打开，请检查 GitHub 附件连接。','empty'),btn('重新载入','soft',()=>show(item)));
  }
 }
 return {show,leave,showVote:()=>{showVote();if(viewer.open)caption()}};
}
