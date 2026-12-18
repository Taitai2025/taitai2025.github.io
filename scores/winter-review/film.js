import {read,bytes} from './vault.js?v=20261218w11';
const stop=()=>new DOMException('Aborted','AbortError');
const isAbort=e=>e?.name==='AbortError';
function typeFor(mime){
  for(const T of [window.MediaSource,window.ManagedMediaSource]){
    if(T?.isTypeSupported?.(mime))return T;
  }
  return null;
}
function update(b,operation){
  return new Promise((res,rej)=>{
    const end=()=>{clear();res()};
    const bad=()=>{clear();rej(Error('浏览器无法解析这段视频'))};
    function clear(){b.removeEventListener('updateend',end);b.removeEventListener('error',bad);b.removeEventListener('abort',bad)}
    b.addEventListener('updateend',end);
    b.addEventListener('error',bad);
    b.addEventListener('abort',bad);
    try{operation()}catch(e){clear();rej(e)}
  });
}
function inside(ranges,t,margin=.05){
  for(let i=0;i<ranges.length;i++){
    if(ranges.start(i)-margin<=t&&ranges.end(i)+margin>t)return ranges.end(i);
  }
  return -1;
}
export class Film{
  constructor(video,track,quality,report){
    this.v=video;this.duration=track.duration;
    this.report=report;
    this.life=new AbortController();
    this.pending=null;this.active=true;this.running=false;
    this.back=18;this.front=30;this.broken=false;
    const offered=track[quality]||track.film;
    if(!offered)throw Error('此版本还没有视频');
    const fallback=track.lite||track.film||offered;
    this.data=typeFor(offered.mime)?offered:fallback;
    const T=typeFor(this.data.mime);
    this.quality=this.data===track.lite?'lite':this.data===track.uhd?'uhd':'film';
    this.idx=t=>Math.max(0,this.data.chunks.findIndex(([a,b],i)=>t>=a&&(t<b||i===this.data.chunks.length-1)));
    this.T=T;
  }
  bind(node,type,listener,once=false){node.addEventListener(type,listener,{once,signal:this.life.signal})}
  async start(at=0,play=true){
    const v=this.v,T=this.T;
    this.wantsPlayback=play;
    this.pending=Math.max(0,Math.min(this.duration-.06,at||0));
    this.report('正在读取加密片段…','busy');
    this.bind(v,'error',()=>{if(v.error)this.fail(Error('此浏览器未能解码视频，请重试或切换画质'))});
    this.bind(v,'waiting',()=>{if(!this.broken)this.report('正在缓冲…','busy')});
    this.bind(v,'playing',()=>this.report('','ok'));
    this.bind(v,'canplay',()=>{if(!this.broken)this.report('','ok')});
    this.bind(v,'ended',()=>this.report('本片播放完毕','done'));
    v.playsInline=true;v.controls=true;v.preload='auto';
    if(!T)return this.whole(play);
    const m=this.m=new T();
    if(T===window.ManagedMediaSource){v.disableRemotePlayback=true;this.bind(m,'startstreaming',()=>this.pump())}
    this.bind(m,'sourceopen',async()=>{
      if(!this.active||this.b)return;
      try{
        const b=this.b=m.addSourceBuffer(this.data.mime);
        m.duration=this.duration;
        await update(b,()=>b.appendBuffer(bytes(this.data.init)));
        if(!this.active)return;
        this.ready=true;
        if(this.pending>0)v.currentTime=this.pending;
        this.bind(v,'seeking',()=>{
          this.pending=null;this.broken=false;this.wantedChange();
        });
        for(const t of ['timeupdate','waiting','play','seeked'])this.bind(v,t,()=>this.pump());
        this.pump();
      }catch(e){this.fail(e)}
    },true);
    v.src=this.url=URL.createObjectURL(m);
    if(play)this.play();
  }
  pauseIntent(){this.wantsPlayback=false}
  play(){
    if(!this.active)return;
    this.wantsPlayback=true;
    if(!this.url)return;
    this.v.play().catch(e=>{
      if(this.active&&!isAbort(e)&&!this.broken)this.report('请点播放器中的播放键继续','ready');
    });
  }
  seek(t,play=false){
    if(!this.active)return;
    t=Math.max(0,Math.min(this.duration-.06,t));
    if(this.ready){
      this.pending=null;
      this.v.currentTime=t;this.broken=false;
      this.wantedChange();
    }else this.pending=t;
    if(play)this.play();
  }
  wantedChange(){
    if(!this.m||!this.ready)return;
    if(this.controller&&this.loading!==this.idx(this.v.currentTime)&&inside(this.b.buffered,this.v.currentTime)<0){
      this.controller.abort();
    }
    this.pump();
  }
  async whole(play){
    const d=this.data,v=this.v;
    if(d.bytes>160000000){
      return this.fail(Error('此浏览器不支持分段播放。请用新版 Safari、Edge 或 Chrome 打开，或在目录中逐曲观看。'));
    }
    try{
      const pieces=[bytes(d.init)];
      for(const c of d.chunks){
        this.report('兼容播放 · 正在载入 '+pieces.length+' / '+d.chunks.length,'busy');
        pieces.push(await read(c.slice(2),this.life.signal));
        if(!this.active)return;
      }
      this.bind(v,'loadedmetadata',()=>{
        this.ready=true;
        v.currentTime=this.pending||0;this.pending=null;
        if(this.active&&this.wantsPlayback&&!v.hidden)this.play();
      },true);
      v.src=this.url=URL.createObjectURL(new Blob(pieces,{type:'video/mp4'}));v.load();
    }catch(e){this.fail(e)}
  }
  async trim(t,force=false){
    const b=this.b;
    const prev=Math.max(0,t-(force?6:this.back)),after=t+(force?15:52);
    if(b.buffered.length&&b.buffered.start(0)<prev-3)await update(b,()=>b.remove(0,prev));
    if(this.active&&b.buffered.length&&b.buffered.end(b.buffered.length-1)>after+4)await update(b,()=>b.remove(after,this.duration+1));
  }
  async pump(){
    if(!this.active||!this.ready||this.broken||!this.b||this.running)return;
    this.running=true;
    const b=this.b,m=this.m,v=this.v,chunks=this.data.chunks;
    let restart=false;
    try{
      while(this.active&&!this.broken){
        let t=this.pending??v.currentTime;
        const first=this.idx(t);
        const pos=inside(b.buffered,t);
        if(pos>=this.duration-.07){
          if(m.readyState==='open'&&!b.updating){
            // Finalize the last scene. Appending after a backward seek reopens MSE.
            m.endOfStream();
          }
          return;
        }
        if(pos>t+(v.paused?9:this.front))return;
        // MSE reports the common audio/video range. AAC packets may end
        // before the 25 fps keyframe (observed 3.882666 vs 4.000).
        // Snap only the next fetch to the cut. Never change the media clock.
        let next=first;
        if(pos>=0){
          const last=this.idx(Math.min(this.duration-.001,pos));
          next=Math.max(first,last);
          if(chunks[last][1]-pos<=.30&&last+1<chunks.length)next=Math.max(next,last+1);
        }else{
          // A seek may land inside that tiny overlap while the next range
          // is absent. Retrieve the missing neighbour, not the same record.
          const c=chunks[first],end=inside(b.buffered,(c[0]+c[1])/2,.01);
          if(end>=0&&end>=c[1]-.30){
            if(t>=end-.05&&first+1<chunks.length)next=first+1;
            else if(first>0&&t<c[0]+.30)next=first-1;
            else if(end>=this.duration-.07)return;
          }
        }
        if(next>=chunks.length)return;
        if(this.previous===next&&this.previousTime===t&&this.prevEnd===pos){
          if(++this.stalls>1)throw Error('片段衔接停滞，请从当前时间重试');
        }else this.stalls=0;
        this.previous=next;this.previousTime=t;this.prevEnd=pos;
        this.loading=next;
        const ctl=this.controller=new AbortController();
        const payload=await read(chunks[next].slice(2),ctl.signal,()=>{
          if(this.active&&v.readyState<3)this.report('正在重新连接附件…','busy');
        });
        if(!this.active||ctl.signal.aborted)throw stop();
        await this.trim(t);
        if(!this.active||ctl.signal.aborted)throw stop();
        try{await update(b,()=>b.appendBuffer(payload))}
        catch(e){
          if(e.name!=='QuotaExceededError')throw e;
          await this.trim(t,true);
          await update(b,()=>b.appendBuffer(payload));
        }
        if(!this.active)return;
        this.controller=null;this.pending=null;
        if(v.readyState>=2)this.report('','ok');
      }
    }catch(e){
      if(isAbort(e)&&this.active)restart=true;
      else this.fail(e);
    }finally{
      this.running=false;this.controller=null;
      if(restart&&this.active)queueMicrotask(()=>this.pump());
    }
  }
  fail(e){
    if(!this.active||isAbort(e)||this.broken)return;
    this.broken=true;
    const msg=e.name==='Error'&&e.message.length<100?e.message:'当前片段载入失败';
    this.report(msg,'bad');
  }
  close(){
    this.wantsPlayback=false;this.active=false;this.life.abort();this.controller?.abort();
    try{if(this.b&&this.m?.readyState==='open'&&this.b.updating)this.b.abort()}catch{}
    this.v.pause();this.v.removeAttribute('src');this.v.load();
    if(this.url)URL.revokeObjectURL(this.url);
    this.url=null;this.m=null;this.b=null;
  }
}
