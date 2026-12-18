import {read} from './vault.js?v=20261218w11';
import {$,time,toast} from './ui.js?v=20261218w11';
// All WAVs are preflighted RIFF PCM24 LE 48 kHz stereo with an individually verified
// header. Encrypted record boundaries may split a sample or a stereo frame.
const RATE=48000,BLOCK=RATE*5;
const context=window.AudioContext||window.webkitAudioContext;
function buffer(ctx,bytes){
 const out=ctx.createBuffer(2,bytes.length/6,RATE);
 for(let channel=0;channel<2;channel++){
   const samples=out.getChannelData(channel);
   for(let i=0,j=channel*3;i<samples.length;i++,j+=6){
    const n=(bytes[j]|(bytes[j+1]<<8)|(bytes[j+2]<<16))<<8;
    samples[i]=n/2147483648;
   }
 }
 return out;
}
export function wavPlayer(api){
 const panel=$('wavPanel'),slider=$('wavSeek'),state=$('wavStatus'),button=$('wavToggle');
 let active=null,dragging=false;
 function title(q,msg){
  if(q!==active)return;
  state.textContent=msg;
  button.textContent=q.playing?'暂停':q.point>=q.total?'重听':'播放';
 }
 function place(q){
  if(!q)return null;
  if(!q.playing||!q.chain.length)return q.point;
  let t=q.ctx.currentTime,pos=q.point;
  for(const node of q.chain){
   if(t<node.start)break;
   if(t>=node.end)pos=node.last;
   else{pos=node.first+Math.floor(RATE*(t-node.start));break}
  }
  return Math.min(q.total,pos);
 }
 function render(q){
  if(q!==active)return;
  if(!dragging)slider.value=String(place(q)/RATE);
  $('wavTime').textContent=time(+slider.value)+' / '+time(q.total/RATE)+' · 影片 '+time(+slider.value+api.current().start);
  slider.setAttribute('aria-valuetext',$('wavTime').textContent);
 }
 function stop(q){
  if(!q)return;
  q.point=place(q);q.playing=false;q.ctl?.abort();q.ctl=null;
  for(const n of q.chain)try{n.source.onended=null;n.source.stop();n.source.disconnect()}catch{}
  q.chain=[];q.loading=false;q.next=q.point;
  clearInterval(q.interval);
  if(q.ctx.state==='running')q.ctx.suspend().catch(()=>{});
  title(q,q.point===q.total?'已播完':'已暂停');render(q);
 }
 function close(){
  if(!active)return;
  const old=active;stop(old);active=null;dragging=false;
  old.cache.clear();old.ctx.close().catch(()=>{});panel.hidden=true;
 }
 async function portion(q,a,b,signal){
   const out=new Uint8Array(6*(b-a));
   let start=q.wav.offset+6*a,pos=0;
   while(pos<out.length){
    const i=q.offsets.findIndex((v,j)=>v<=start&&q.offsets[j+1]>start);
    if(i<0)throw Error('PCM length');
    let d=q.cache.get(i);
    if(!d){
     d=await read(q.wav.refs[i],signal,()=>{if(!signal.aborted)title(q,'网络重连中…')});
     if(signal.aborted)throw new DOMException('Aborted','AbortError');
     if(q.cache.size>=2)q.cache.delete(q.cache.keys().next().value);
     q.cache.set(i,d);
    }
    const off=start-q.offsets[i],n=Math.min(out.length-pos,d.length-off);
    if(n<=0)throw Error('PCM offset');
    out.set(d.subarray(off,off+n),pos);pos+=n;start+=n;
   }
   return buffer(q.ctx,out);
 }
 async function pump(q){
  if(!q||q!==active||!q.playing||q.loading||q.next===q.total)return;
  const sig=q.ctl.signal;
  q.loading=true;
  try{
   while(q.playing&&!sig.aborted&&q.next<q.total&&q.next-place(q)<RATE*20){
    const a=q.next,b=Math.min(q.total,a+BLOCK);
    const buf=await portion(q,a,b,sig);
    if(sig.aborted||active!==q)return;
    const src=q.ctx.createBufferSource();
    src.buffer=buf;src.connect(q.gain);
    // Schedule on the audio clock without an overlap or gap. Do not skip
    // samples if a slow link forces rebuffering.
    const start=q.chain.length&&q.chain.at(-1).end>=q.ctx.currentTime+.01?q.chain.at(-1).end:q.ctx.currentTime+.055;
    const end=start+(b-a)/RATE;
    const packet={source:src,start,end,first:a,last:b};
    q.chain.push(packet);q.next=b;
    src.onended=()=>{
     if(sig.aborted||active!==q)return;
     src.disconnect();packet.finished=true;
     while(q.chain[0]?.finished)q.point=q.chain.shift().last;
     if(q.point>=q.total){stop(q);return}
     if(!q.chain.length)title(q,'正在缓冲…');
     pump(q);
    };
    src.start(start);
    title(q,'原混音 · 24 bit / 48 kHz');
   }
  }catch(e){
   if(q===active&&!sig.aborted){stop(q);title(q,'连接中断，点播放从此处重试')}
  }finally{if(q.ctl?.signal===sig)q.loading=false}
 }
 async function play(q){
   if(!q||active!==q||q.playing)return;
   api.pause();
   if(q.point>=q.total)q.point=0;
   q.next=q.point;q.playing=true;
   const ctl=q.ctl=new AbortController();
   title(q,'正在载入无损录音…');render(q);
   try{await q.ctx.resume()}catch{if(q===active&&!ctl.signal.aborted){stop(q);title(q,'请重新点播放')}return}
   if(ctl.signal.aborted||q!==active)return;
   q.interval=setInterval(()=>{render(q);pump(q)},200);
   pump(q);
 }
 function open(file,at=null){
   if(active){close();if(at===null)return}
   const n=(file.bytes-file.offset)/6;
   if(!context||!Number.isSafeInteger(n)||![44,102].includes(file.offset)||Math.abs(n/RATE-(api.current().end-api.current().start))>.001){
     toast('本设备暂不能分段试听，仍可下载 WAV');return;
   }
   const offsets=[0];for(const ref of file.refs)offsets.push(offsets.at(-1)+ref[3]);
   if(offsets.at(-1)!==file.bytes){toast('音频目录校验失败');return}
   let ctx;
   try{ctx=new context({sampleRate:RATE,latencyHint:'playback'})}catch{try{ctx=new context()}catch{toast('本设备暂不能分段试听');return}}
   const gain=ctx.createGain();gain.gain.value=+$('wavGain').value;gain.connect(ctx.destination);
   const t=Math.max(0,Math.min(n/RATE-.08,(at??api.position())-api.current().start));
   const q=active={ctx,wav:file,total:n,offsets,point:t>0&&t<n/RATE?Math.round(t*RATE):0,gain,cache:new Map(),chain:[],playing:false};
   panel.hidden=false;slider.max=String(n/RATE);render(q);play(q);
 }
 $('wavGain').oninput=()=>{if(active)active.gain.gain.setTargetAtTime(+$('wavGain').value,active.ctx.currentTime,.015)};
 slider.oninput=()=>{dragging=true;if(active)render(active)};
 slider.onchange=()=>{
   const q=active;if(!q)return;
   const at=+slider.value,run=q.playing;dragging=false;
   stop(q);q.point=Math.min(q.total,Math.max(0,Math.round(at*RATE)));render(q);
   if(run)play(q);else title(q,'已暂停');
 };
 button.onclick=()=>{if(active?.playing)stop(active);else play(active)};
 $('wavBack').onclick=()=>{if(active){const t=place(active)/RATE+api.current().start;close();api.jump(api.current().id,t)}};
 $('wavClose').onclick=close;
 return {open,close,active:()=>!!active,play:()=>play(active),stop:()=>stop(active),position:()=>active?place(active)/RATE+api.current().start:null};
}
