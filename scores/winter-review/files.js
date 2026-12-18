import {bytes,read} from './vault.js?v=20261218w11';
import {$,btn,el,toast,close,modal,download} from './ui.js?v=20261218w11';
const size=n=>n>1000000000?(n/1000000000).toFixed(2)+' GB':(n/1000000).toFixed(1)+' MB';
function streamMeta(r,key){
 const d=r[key],label=key==='lite'?'流畅':key==='uhd'?'4K':'高清';
 return {name:r.id+' '+r.title+' · '+label+'审片.mp4',bytes:d.bytes,init:d.init,refs:d.chunks.map(c=>c.slice(2))};
}
function type(name){
 if(/\.wav$/i.test(name))return 'audio/wav';
 if(/\.mp4$/i.test(name))return 'video/mp4';
 if(/\.png$/i.test(name))return 'image/png';
 return 'image/jpeg';
}
async function smallDigest(all){
 const hash=await crypto.subtle.digest('SHA-256',await all.arrayBuffer());
 return Array.from(new Uint8Array(hash),v=>v.toString(16).padStart(2,'0')).join('');
}
import {wavPlayer} from './pcm.js?v=20261218w11';
export function files(api){
 const pcm=wavPlayer(api);
 let busy,previewUrl=null,disposed=false,previewJob=null;
 const audio=$('listen'),meter=$('fileState'),cancel=$('stopDownload');
 function revoke(){
  audio.onloadedmetadata=null;
  if(previewUrl){audio.pause();audio.removeAttribute('src');audio.load();URL.revokeObjectURL(previewUrl);previewUrl=null}
  audio.hidden=true;
 }
 function show(msg,state){
  meter.hidden=!msg;$('fileMsg').textContent=msg;cancel.hidden=state!=='busy';
  meter.classList.toggle('bad',state==='bad');
 }
 function cancelNow(){busy?.abort()}
 function stopPreview(){
  pcm.close();
  if(previewJob)previewJob.abort();
  audio.onloadedmetadata=null;audio.pause();
 }
 cancel.onclick=cancelNow;
 async function get(f,hear=false,inViewer=false,from=null){
   if(!f)return toast('此项目尚未载入');
   if(busy)return toast('有一个文件正在处理，请等待或先取消');
   const ctrl=busy=new AbortController(),signal=ctrl.signal;
   const source=api.current().id,seqTime=Math.max(0,Math.min(api.current().end-.08,from??api.position())-api.current().start);
   if(hear)previewJob=ctrl;
   const useFile=!hear&&f.bytes>40000000&&typeof window.showSaveFilePicker==='function';
   const limit=/iPhone|iPad|Android/.test(navigator.userAgent)?210000000:670000000;
   let writer,parts=[],loaded=0;
   const state=(msg,kind)=>{
     show(msg,kind);
     if(inViewer&&kind!=='busy')toast(msg);
     if(inViewer&&kind==='busy'){$('rawImage').dataset.working='1';$('rawImage').textContent=msg}
   };
   function progress(){state('正在准备 '+Math.floor(loaded/f.bytes*100)+'% · '+size(f.bytes),'busy')}
   try{
     if(hear&&f.bytes>limit){state('本片无损音频较大，请用桌面版 Chrome 或 Edge 下载 WAV，或在目录里逐曲试听。','bad');return}
     if(!useFile&&f.bytes>limit){state('这个文件需要 '+size(f.bytes)+'。请用支持直接写入文件的桌面版 Chrome 或 Edge 下载，或分曲保存。','bad');return}
     if(!hear&&useFile){
       const handle=await window.showSaveFilePicker({suggestedName:f.name});
       if(signal.aborted)return;
       writer=await handle.createWritable();
     }
     if(hear){api.pause();revoke()}
     progress();
     async function write(b){
       if(signal.aborted)throw new DOMException('Aborted','AbortError');
       if(writer)await writer.write(b);else parts.push(b);
       loaded+=b.length;progress();
     }
     if(f.init)await write(bytes(f.init));
     for(const ref of f.refs)await write(await read(ref,signal,()=>state('附件重连中…','busy')));
     if(signal.aborted)throw new DOMException('Aborted','AbortError');
     if(loaded!==f.bytes)throw Error('length');
     if(writer){
       await writer.close();writer=null;state('文件已保存 · '+f.name,'ok');
     }else{
       const all=new Blob(parts,{type:type(f.name)});parts=[];
       if(f.sha&&f.bytes<20000000&&(await smallDigest(all))!==f.sha)throw Error('checksum');
       if(disposed||signal.aborted)return;
       if(hear){
        if(api.mode()!=='film'||api.current().id!==source||previewJob!==ctrl)return;
        audio.src=previewUrl=URL.createObjectURL(all);audio.hidden=false;
        const url=previewUrl;
        audio.onloadedmetadata=()=>{
         if(disposed||signal.aborted||api.mode()!=='film'||api.current().id!==source||url!==previewUrl||!$('film').paused)return;
         if(seqTime>0&&seqTime<audio.duration)audio.currentTime=seqTime;
         audio.play().catch(()=>{});
        };
        state('原混音 WAV 已就绪 · '+f.name,'ok');
       }else{
        download(f.name,all,type(f.name));state('已交给浏览器保存 · '+f.name,'ok');
       }
     }
   }catch(e){
    if(writer)try{await writer.abort()}catch{}
    if(!disposed)state(e.name==='AbortError'?'已取消。':'文件准备失败，请检查网络和设备可用空间后重试。',e.name==='AbortError'?'ok':'bad');
   }finally{
    if(busy===ctrl)busy=null;
    if(previewJob===ctrl)previewJob=null;
    if(inViewer){delete $('rawImage').dataset.working;$('rawImage').textContent=$('rawImage').dataset.label||'存原图'}
   }
 }
 function update(){
   const r=api.current();stopPreview();revoke();
   if(!busy)show('');
   $('listenWav').disabled=!r.wav;$('saveWav').disabled=!r.wav;
   $('saveCover').disabled=!r.cover;$('saveMovie').disabled=!r.film;
   $('listenWav').hidden=false;
   if(r.wav)$('saveWav').title='原混音 · '+size(r.wav.bytes);
 }
 function listenAt(at=null){
  const file=api.current().wav;
  if(!file)return;
  if(window.AudioContext||window.webkitAudioContext){
   if(busy&&!pcm.active()){toast('已有下载任务，请完成后再试听');return}
   revoke();pcm.open(file,at);
  }else get(file,true,false,at);
 }
 $('listenWav').onclick=()=>listenAt();
 $('saveWav').onclick=()=>get(api.current().wav);
 $('saveCover').onclick=()=>get(api.current().cover);
 $('saveMovie').onclick=()=>{
   const r=api.current(),bs=[];
   for(const [k,s] of [['uhd','4K 审片版'],['film','1080p 高清'],['lite','540p 流畅']]){
     if(!r[k])continue;
     bs.push(btn(s+' · '+size(r[k].bytes),'soft',()=>{close();get(streamMeta(r,k))}));
   }
   modal('保存网络审片 MP4',[el('p','请选择画质。视频保留成片中的音轨。大文件请用桌面版 Chrome 或 Edge 直接保存到磁盘。','hint')],bs);
 };
 audio.onplay=()=>{if(!audio.paused&&previewUrl&&api.mode()==='film')api.pause();else audio.pause()};
 $('film').addEventListener('play',()=>{if(!$('film').paused){stopPreview();revoke()}});
 function pauseForNote(){
  if(pcm.active()){pcm.stop();return {at:pcm.position(),resume:pcm.play}}
  if(previewUrl&&!audio.hidden&&audio.readyState){audio.pause();return {at:audio.currentTime+api.current().start,resume:()=>audio.play().catch(()=>{})}}
  return null;
 }
 return {update,get,listenAt,pauseForNote,soundTime:()=>pcm.position()??(previewUrl&&!audio.hidden?audio.currentTime+api.current().start:null),pause:stopPreview,cancel:()=>{disposed=true;pcm.close();cancelNow();revoke()},busy:()=>!!busy};
}
