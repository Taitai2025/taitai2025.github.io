import L from './ledger.js?v=20261218w11';
import {$,el,btn,time,download,confirmAction,toast} from './ui.js?v=20261218w11';
import {asText} from './records.js?v=20261218w11';
export function coverage(api){
 const v=$('film'),s=api.state;
 let running=null,record,clock,limit,oldQuality,qualityKey='',dirty=false,then=0;
 s.history=s.history||{};
 function init(r){
   reset();
   if(!r)return;
   running=r.id;limit=L.duration(r.frames);
   record=s.history[r.id]=L.restore(s.history[r.id],limit);
   clock=new L.Clock(record,limit);oldQuality=null;qualityKey='';show();
 }
 const reason=(end=false)=>{
  if(!running||api.mode()!=='film'||!v.currentSrc)return '尚未播放';
  if(v.error)return '播放中断';
  if(v.seeking)return '正在定位';
  if(document.pictureInPictureElement===v||v.webkitPresentationMode==='picture-in-picture')return '画中画不计入';
  if(!end&&(v.paused||v.ended))return '已暂停';
  if(v.playbackRate!==1)return '仅原速计入';
  if(v.muted||v.volume===0)return '静音不计入';
  if(document.visibilityState!=='visible'||!document.hasFocus()||document.querySelector('dialog[open]'))return '窗口未在前台';
  const box=v.getBoundingClientRect();
  const w=Math.max(0,Math.min(innerWidth,box.right)-Math.max(0,box.left)),h=Math.max(0,Math.min(innerHeight,box.bottom)-Math.max(0,box.top));
  if((document.fullscreenElement!==v&&(!box.height||!box.width||w*h<box.width*box.height*.95))||document.body.classList.contains('drawer'))return '播放器未完整可见';
  if(v.readyState<2)return '正在缓冲';
  return '';
 };
 const inside=(a,b)=>{
  const x=v.played;
  for(let i=0;i<x.length;i++)if(x.start(i)<=a+.000002&&x.end(i)>=b-.000002)return true;
  return false;
 };
 function updateQuality(){
  if(!record||!v.getVideoPlaybackQuality||!v.currentSrc)return;
  const x=v.getVideoPlaybackQuality();
  if(!x||!Number.isSafeInteger(x.totalVideoFrames)||!Number.isSafeInteger(x.droppedVideoFrames))return;
  if(qualityKey!==v.currentSrc){oldQuality=null;qualityKey=v.currentSrc}
  if(!record.quality)record.quality={total:0,dropped:0};
  const a=x.totalVideoFrames,b=x.droppedVideoFrames;
  if(!oldQuality||a<oldQuality[0]||b<oldQuality[1])oldQuality=[0,0];
  record.quality.total+=a-oldQuality[0];record.quality.dropped+=b-oldQuality[1];
  oldQuality=[a,b];
 }
 function flush(){
   if(!dirty)return;dirty=false;then=performance.now();s.save(false);
 }
 function show(){
  if(!record)return;
  const n=L.total(record.ranges),q=record.quality;
  $('viewed').textContent=L.percent(n,limit)+' · '+time(n/L.US)+' / '+time(limit/L.US);
  $('continuous').textContent='最长连续 '+time(L.span(record.longest)/L.US,true)+(q?'　丢帧 '+q.dropped+' / '+q.total:'');
  $('eligible').textContent=reason()||'原速记录中';
  if($('places').open){
   const gaps=L.gaps(record.ranges,limit);
   $('holes').replaceChildren(...(gaps.length?gaps.map(([a,b])=>btn(time(a/L.US,true)+' – '+time(b/L.US,true),'soft',()=>api.jump(running,Math.max(0,a/L.US-1)))):[el('p','本机记录已覆盖全片。','hint')]));
  }
 }
 function point(end=false,seed=false){
  if(!clock||running!==api.current().id)return;
  updateQuality();
  const ok=reason(end);
  const now=performance.now();
  // The browser can truncate the rational video endpoint to an integer microsecond. Never infer a missing frame.
  const exact=v.ended && Math.abs(v.currentTime-limit/L.US)<=.000002 && Math.abs(v.duration-limit/L.US)<=.000002 ? limit/L.US : v.currentTime;
  if(clock.point(exact,now,!ok||(seed&&ok==='正在缓冲'),inside)){
   const q=$('quality').value;
   record.profiles=record.profiles||[];
   if(['film','lite','uhd'].includes(q)&&!record.profiles.includes(q))record.profiles.push(q);
   dirty=true;
  }
  if(api.mode()==='film'&&!v.seeking&&Number.isFinite(v.currentTime)&&v.currentTime>1&&v.currentSrc){
    s.progress[running]=v.ended?0:v.currentTime;
    if(performance.now()-then>12000)dirty=true;
  }
  if(performance.now()-then>12000)flush();
 }
 function reset(){
  if(clock){point(true);clock.reset();flush()}
  pausedAt=null;running=null;record=clock=null;oldQuality=null;
 }
 let pausedAt=null;
 function cut(){pausedAt=null;clock?.reset();show()}
 function pauseBoundary(){
   const prior=clock?.last;
   point(true);
   const high=clock?.last;
   const retain=prior&&high&&!v.ended&&!reason(true)&&record.ranges.some(([a,b])=>a<=high.t&&b>=high.t);
   cut();
   if(retain)pausedAt={src:v.currentSrc,point:high.t,wall:performance.now(),record};
   flush();
 }
 function onResume(){
   const mark=pausedAt;pausedAt=null;
   if(!mark||mark.record!==record||mark.src!==v.currentSrc||reason())return;
   const a=mark.point,b=L.bounded(L.us(v.currentTime),limit);
   // Chrome may advance its final audio quantum between pause delivery and
   // play. Require a native played interval, current eligibility, no
   // intervening seek/blur/rate/source change and plausible elapsed time.
   // Never merge the two takes as a single uninterrupted viewing.
   if(b>a&&b-a<=120000&&b-a<=(performance.now()-mark.wall)*1000+2000&&inside(a/L.US,b/L.US)){
     L.include(record.ranges,a,b);dirty=true;
   }
 }
 function userPause(){
  if(v.paused)return;
  point();v.pause();pauseBoundary();
 }
 function exported(){
   const names={uhd:'4K · AV1',film:'1080p · H.264',lite:'540p · H.264'};
   return {
     edition:'冬之韵 · R11 · 浏览器审片',reviewer:s.me.name,exported:new Date().toISOString(),
     rule:'前台、画面至少 95% 可见、非画中画、原速且播放器未静音的播放时间并集。时间单位为秒。帧号依原成片 25 估算，从 0 起。浏览器不能证实审片人实际听见或看见全部内容。',
     entries:[...api.rows.values()].map(r=>{
       const end=L.duration(r.frames),rec=L.restore(s.history[r.id],end),q=api.entry(r.id),sec=pair=>pair.map(n=>n/L.US);
       return {id:r.id,title:r.title,version:r.version||'R11',timeline:r.timeline||('R11/'+r.id+'/'+r.frames),frames:r.frames,duration:r.duration,
         profiles:(rec.profiles||[]).map(x=>names[x]),chapters:r.marks.map(([t,title])=>({start:t,label:title,at:time(t,true),frame:L.frame(L.us(t),r.frames)})),covered:L.total(rec.ranges)/L.US,percent:L.percent(L.total(rec.ranges),end),
         ranges:rec.ranges.map(sec),longest:sec(rec.longest),missing:L.gaps(rec.ranges,end).map(sec),playback:rec.quality,
         choices:q.votes,notes:q.notes.map(n=>({...n,chapter:n.source==='选稿'?'':r.marks.filter(m=>m[0]<=n.time).at(-1)?.[1]||'',at:n.source==='选稿'?'':time(n.time,true),frame:n.source==='选稿'?null:L.frame(L.us(n.time),r.frames)}))};
     })
   };
 }
 $('reportJSON').onclick=()=>{point();download('冬之韵 · 审片与选稿.json',JSON.stringify(exported(),null,2),'application/json')};
 $('reportText').onclick=()=>{
  point();const x=exported(),lines=[asText(s.me,api.rows,time),'','播放记录',x.rule];
  for(const r of x.entries)lines.push('',r.id+' '+r.title+'　'+r.percent+'　最长 '+time(r.longest[1]-r.longest[0],true),
    '版本　'+r.version+' · '+r.timeline+'　画质　'+(r.profiles.join('、')||'暂无记录'),
    '丢帧　'+(r.playback?r.playback.dropped+' / '+r.playback.total:'无统计'),
    '章节　'+r.chapters.map(c=>c.at+' '+c.label).join(' · '),
    ...r.notes.map(n=>n.source==='选稿'?'选稿　'+n.text:'意见　'+n.at+' · '+(n.source||'视频')+' · 原片帧 '+n.frame+' · '+n.chapter+' · '+n.text),
    '未播　'+(r.missing.map(p=>p.map(t=>time(t,true)).join('–')).join('，')||'无'));
  download('冬之韵 · 审片与选稿.txt','\uFEFF'+lines.join('\n'));
 };
 $('places').ontoggle=show;
 $('resetClock').onclick=()=>confirmAction('清除本片播放记录？','只清除本机此片的播放与丢帧统计，保留选稿和批注。',()=>{
   const r=api.current();reset();delete s.history[r.id];delete s.progress[r.id];init(r);
   const q=v.getVideoPlaybackQuality?.();if(q){qualityKey=v.currentSrc;oldQuality=[q.totalVideoFrames,q.droppedVideoFrames]}
   s.save(false);toast('本片播放记录已清除');
 });
 for(const e of ['seeking','ratechange','volumechange','enterpictureinpicture','leavepictureinpicture','emptied'])v.addEventListener(e,cut);
 v.addEventListener('play',onResume);
 for(const e of ['play','seeked','loadedmetadata','canplay','playing'])v.addEventListener(e,()=>{
   if(v.paused||v.ended||v.seeking)return;
   point(false,true);show();
 });
 v.addEventListener('waiting',()=>{if(!v.paused&&!v.ended&&!v.seeking){point(false,true);cut();point(false,true)}});
 v.addEventListener('timeupdate',()=>{if(!v.paused&&!v.ended&&!v.seeking)point();show()});
 setInterval(()=>{if(clock&&!v.paused&&!v.ended&&!v.seeking&&v.readyState>=2)point()},150);
 v.addEventListener('pause',()=>{if(clock?.last)pauseBoundary();else show()});
 v.addEventListener('ended',()=>{point(true);cut();flush()});
 for(const e of ['blur','focus','resize'])window.addEventListener(e,cut);
 document.addEventListener('fullscreenchange',cut);
 document.addEventListener('visibilitychange',()=>{cut();flush()});
 window.addEventListener('scroll',()=>{if(reason(true)){pausedAt=null;clock?.reset()}},{passive:true});
 return {init,reset,cut,flush,userPause,sample:()=>{if(!v.paused&&!v.seeking&&!v.ended)point()}};
}
