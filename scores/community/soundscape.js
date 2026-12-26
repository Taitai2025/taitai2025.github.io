/* 国乐同台 · 声游七境. The home player and the enlarged scroll share
   a single performance, including the current sound and playback position. */
(() => {
  'use strict';
  const stage = document.querySelector('.stage .stage-listen');
  const deck = document.querySelector('#listen');
  const header = document.querySelector('.site-header .header-end');
  if (!stage && !header) return;
  const $ = (root,selector) => root.querySelector(selector);
  const make = (name,cls,html='') => {
    const e = document.createElement(name);
    e.className = cls;
    e.innerHTML = html;
    return e;
  };
  const svg = path => '<svg viewBox="0 0 24 24" width="22" height="22" fill="none" stroke="currentColor" stroke-width="1.4" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">'+path+'</svg>';
  const expand = svg('<path d="M4 10V4h6m4 0h6v6m0 4v6h-6m-4 0H4v-6"/>');
  const close = svg('<path d="M5 5l14 14M5 19 19 5"/>');
  const play = '<i class="music-symbol" aria-hidden="true"></i>';
  const bars = '<i class="music-lines" aria-hidden="true"><i></i><i></i><i></i><i></i><i></i></i>';
  const motion = window.matchMedia?.('(prefers-reduced-motion: reduce)');
  let animated = !motion?.matches;
  const chapters=[
    {key:'spring',name:'弦上春山',instrument:'古筝',duration:68, air:'溪水', ink:'jade',
      hint:'轻点湖面，惊起白鹭', trick:'滑过五弦，听一串刮奏',alt:'月出青山，渔人撑起一只带篷的小船，雁阵从月下飞过。'},
    {key:'rain',name:'江南听雨',instrument:'二胡',duration:59, air:'檐雨',ink:'paper',
      hint:'轻点水面，唤来游鱼', trick:'按住运弓，滑向另一个音',alt:'雨脚落在江南石桥下，红伞随着一叶乌篷船缓缓穿过柳枝。'},
    {key:'dragon',name:'端午竞渡',instrument:'鼓乐',duration:50.78,air:'江水',ink:'paper',
      hint:'跟着鼓点敲，助红舟争先',trick:'换个落槌处，听轻重与回响',alt:'两艘龙舟在水中竞渡，红舟的桨手听着你的鼓声划桨。'},
    {key:'harvest',name:'秋野牧笛',instrument:'竹笛',duration:54.6,air:'田野',ink:'paper',
      hint:'轻点稻田，惊起白鹭',trick:'按住续吹，松手换气',alt:'层层梯田泛起金浪，一位牧童骑在牛背上吹笛，白鹭掠过田野。'},
    {key:'dunes',name:'大漠驼铃',instrument:'中阮',duration:60.875,air:'朔风',ink:'ochre',
      hint:'轻点沙丘，放飞彩绸',trick:'按住一音，听拨片来回弹挑',alt:'斜阳照在金色沙脊上，长长的驼队踏着余晖上路。'},
    {key:'snow',name:'雪庭听琴',instrument:'古琴',duration:64.354,air:'庭风',ink:'jade',
      hint:'轻点庭院，风卷梅雪',trick:'轻点听散音，按住听泛音',alt:'飞雪落在梅枝与屋瓦上，庭前一位琴人正临风鼓琴。'},
    {key:'lantern',name:'上元灯市',instrument:'琵琶',duration:53.45,air:'街市',ink:'ochre',
      hint:'轻点灯市，放起一盏天灯',trick:'按住一音，听轮指连成线',alt:'上元夜，鱼灯游过长街，人群在灯火间穿行，烟花照亮屋檐。'}
  ];
  const pitches=[1,2,3,5,6];
  const scale=[1,1.122462,1.259921,1.498307,1.681793];
  const syllables=['宫','商','角','徵','羽'];
  const drums=['鼓心','鼓面','鼓边','木梆','小锣'];
  const labels=key=>key==='dragon'?drums:syllables;
  const root='/scores/landscape/';
  const version='?v=261226a';
  const path='/scores/sound/';
  const urlKey=()=>new URL(location.href).searchParams.get('scene');
  const lookup=key=>chapters.findIndex(c=>c.key===key);
  const offset=(i,n)=>chapters[(i+n+chapters.length)%chapters.length];
  let chapter=deck?Math.max(0,lookup(urlKey())):0;
  let scene=chapters[chapter];
  const links=new Map();
  function loadJS(file){
    if(!links.has(file))links.set(file,new Promise((resolve,reject)=>{
      const script=document.createElement('script');
      script.async=true;
      script.onload=resolve;
      script.onerror=()=>{links.delete(file);script.remove();reject(new Error(file))};
      script.src=root+file+'.js'+version;
      document.head.append(script);
    }));
    return links.get(file);
  }
  // The scene modules and the instrument modules use the same local image loader.
  // Keep only the active illustration and a small, bounded cache of decoded images.
  const images=new Map();
  function picture(folder,name){
    const uri=(name.startsWith('river')?path:root+folder+'/')+name+version;
    const previous=images.get(uri);
    if(previous){images.delete(uri);images.set(uri,previous);return previous}
    const job=(async()=>{
      const image=new Image();
      image.decoding='async';
      await new Promise((resolve,reject)=>{
        image.onload=resolve;
        image.onerror=reject;
        image.src=uri;
      });
      if (image.decode) await image.decode().catch(()=>{});
      return image;
    })();
    job.catch(()=>images.delete(uri));
    images.set(uri,job);
    if(images.size>4)images.delete(images.keys().next().value);
    return job;
  }
  async function artwork(folder,key,r){
    await loadJS(folder+'/'+key);
    const factory=(folder==='art'?window.GuoyueScenes:window.GuoyueInstruments)[key];
    const files=factory.assets(r);
    const bank=await Promise.all(files.map(n=>picture(folder,n)));
    const asset=name=>bank[files.indexOf(name)];
    return {factory,asset,files:files.join('/')};
  }

  const activations=new Set(),hands=new Map(),spectrum=new Float32Array(5);
  const ripples=[],touches=new Float32Array(5);
  const clamp=(t,min=0,max=1)=>Math.min(max,Math.max(min,t));
  let panel,modal,nowPlaying,launch,controls,surface,keys,live,seek,volume,handle,trigger;
  let bankVisible=false,stageVisible=!!stage,expanded=false,lab=null;
  let lastTouch=-Infinity,noteCount=0,calmTimer,blank=false;
  const openStudio=()=>lab?.open;
  const visibleHere=()=>bankVisible||expanded||openStudio();
  const time = t => Math.floor(t/60)+':'+String(Math.floor(t%60)).padStart(2,'0');
  const report = text => {
    if (!live) return;
    live.textContent = text;
    live.hidden = !text;
    if (live.hidden) return;
    window.clearTimeout(calmTimer);
    calmTimer = window.setTimeout(() => report(''),5800);
  };
  // The media elements, sampler and drawing all use the same output bus.
  // Nothing requests an audio file before a visitor starts playing.
  const track=new Audio(), field=new Audio();
  track.preload=field.preload='none';
  field.loop=true;
  let audioOn=false,airOn=false,autoNext=false,initiated=false;
  let gain=.68,prevGain=gain,context,master,analyser,energy,envelope,musicGain,ambientGain;
  const voices=new Set(), samples=new Map(), buffers=new Map();
  function mix(){
    const main=scene.key==='spring'?.71:1;
    const a=audioOn?.49:.88;
    if(master) {
      master.gain.setTargetAtTime(gain,context.currentTime,.014);
      musicGain.gain.setTargetAtTime(main,context.currentTime,.046);
      ambientGain.gain.setTargetAtTime(a,context.currentTime,.18);
    } else {
      track.volume=gain*main;field.volume=gain*a;
      for(const voice of voices)if(voice.player)voice.player.volume=gain*voice.amount;
    }
  }
  function unlock(){
    const AudioEngine=window.AudioContext||window.webkitAudioContext;
    if(!context&&AudioEngine){
      try{
        context=new AudioEngine();
        analyser=context.createAnalyser();analyser.fftSize=2048;
        analyser.smoothingTimeConstant=.56;
        analyser.minDecibels=-85;analyser.maxDecibels=-18;
        energy=new Uint8Array(analyser.frequencyBinCount);
        envelope=new Uint8Array(analyser.fftSize);
        master=context.createGain();musicGain=context.createGain();ambientGain=context.createGain();
        master.gain.value=gain;
        const limiter=context.createDynamicsCompressor();
        limiter.threshold.value=-5;limiter.knee.value=5;limiter.ratio.value=12;
        limiter.attack.value=.003;limiter.release.value=.18;
        analyser.connect(master).connect(limiter).connect(context.destination);
        context.createMediaElementSource(track).connect(musicGain).connect(analyser);
        context.createMediaElementSource(field).connect(ambientGain).connect(analyser);
        track.volume=field.volume=1;
      }catch{
        context?.close().catch(()=>{});
        analyser=master=context=musicGain=ambientGain=null;
      }
    }
    if(context&&context.state!=='running')context.resume().catch(()=>{});
    mix();
  }
  const voicesByKey={
    spring:['pluck',1,.81],rain:['bow',293.665/439.5,.76],harvest:['flute',293.665/443.8,.88],
    dunes:['ruan',146.832/146.5,.84],snow:['qin',87.307/73.4,.84],lantern:['lute',293.665/591,.75]
  };
  const drumsByPitch=[['heart',1,.87],['skin',1.25,.62],['rim',.79,.78],['sticks',1.18,.81],['gong',.96,.78]];
  const clip=name=>(name==='pluck'?path:root+'audio/')+name+'.mp3';
  function bytes(name){
    if(!samples.has(name)){
      const job=fetch(clip(name)).then(r=>{
        if(!r.ok)throw new Error(name);return r.arrayBuffer()
      }).catch(e=>{samples.delete(name);throw e});
      samples.set(name,job);
    }
    return samples.get(name);
  }
  function buffer(name){
    if(!buffers.has(name)){
      const job=bytes(name).then(raw=>context.decodeAudioData(raw.slice(0))).then(b=>{
        // Crossfade equal-length regions inside a held bow or breath. Preserve
        // the beginning of the sample for a single natural attack.
        if(name==='bow'||name==='flute'){
          const st=Math.floor(b.sampleRate*(name==='bow'?.43:.53575));
          const end=Math.floor(b.sampleRate*(name==='bow'?1.0829:1.48983));
          const n=Math.floor(b.sampleRate*.072);
          for(let c=0;c<b.numberOfChannels;c++){
            const v=b.getChannelData(c);
            for(let j=0;j<n;j++){
              const k=.5-.5*Math.cos(Math.PI*j/n);
              v[end-n+j]=v[end-n+j]*(1-k)+v[st-n+j]*k;
            }
          }
          return {b,st:st/b.sampleRate,end:end/b.sampleRate};
        }
        return {b};
      }).catch(e=>{buffers.delete(name);samples.delete(name);throw e});
      buffers.set(name,job);
    }
    return buffers.get(name);
  }
  function prime(key=scene.key) {
    const names=key==='dragon'?drumsByPitch.map(d=>!context&&d[0]==='sticks'?'sticks-double':d[0]):[voicesByKey[key][0]];
    if(key==='snow')names.push('harmonic');
    return Promise.all(names.map(name=>context?buffer(name):bytes(name)));
  }
  let noteEpoch=0,solo=null;
  function damp(){
    noteEpoch++;
    for(const v of voices)v.stop(.025);
    solo=null;
  }
  function silence(){
    stopSequence();
    hands.forEach(gesture=>gesture.end(true));
    hands.clear();damp();
  }
  const monophonic=()=>scene.key==='rain'||scene.key==='harvest';
  const connects=(a,b)=>a>=0&&(scene.key==='harvest'||(scene.key==='rain'&&(a<3)===(b<3)));
  // Native HTML audio on devices without Web Audio. A very short tap can end
  // before playing fires, so time the minimum breath from audible playback.
  function nativeVoice(name,ratio,amount,options,wind){
    const player=new Audio(clip(options.name||name));
    player.preservesPitch=false;player.webkitPreservesPitch=false;
    player.loop=wind;player.playbackRate=ratio;player.volume=clamp(gain*amount);
    let begun=0,minimum=0,expired=false,pending,timer;
    const finish=()=>{
      if(expired)return;
      expired=true;clearTimeout(pending);clearTimeout(timer);
      player.pause();voices.delete(v);
    };
    const schedule=()=>{
      if(!begun||expired||!minimum)return;
      clearTimeout(timer);timer=setTimeout(finish,Math.max(0,begun+minimum*1000-performance.now()));
    };
    const v={player,amount,bend(to){player.playbackRate=to},stop(_,minTime=0){
      if(!minTime){finish();return}
      minimum=minTime;schedule();
    }};
    voices.add(v);
    player.onended=finish;
    player.onplaying=()=>{
      if(!begun)begun=performance.now();
      schedule();
    };
    const begin=()=>{
      if(expired)return;
      player.play().catch(()=>{
        if(!expired){finish();report('音色暂时无法播放，请重试。')}
      });
    };
    // Some native media stacks rewind at a loop boundary but leave
    // playback paused. Resume only the current, still-held breath or bow.
    player.onseeked=()=>{
      if(wind&&!expired&&!minimum&&!document.hidden&&player.paused&&player.currentTime<.03)begin();
    };
    if(options.duration)minimum=options.duration;
    if(options.delay)pending=setTimeout(begin,options.delay*1000);else begin();
    return v;
  }
  function noteOn(index,velocity=1,from=-1,blind=false){
    const key=scene.key,isDrum=key==='dragon',epoch=noteEpoch;
    const [name,base,intensity]=isDrum?drumsByPitch[index]:voicesByKey[key];
    const volume=intensity*velocity*(audioOn?.77:1);
    const wind=monophonic();
    if(wind)solo?.release(true);
    const start=performance.now();
    let closed=false,cut=false,main=null,repeatId,rate=base*(isDrum?1:scale[index]);
    const expired=()=>cut||epoch!==noteEpoch||document.hidden||key!==scene.key;
    function pluck(info,ratio,amount,options={}){
      if(expired())return;
      while(voices.size>=12){
        const old=voices.values().next().value;
        old.stop(.016);voices.delete(old);
      }
      if(!context)return name==='sticks'?nativeVoice('sticks-double',1,amount,{},false):nativeVoice(name,ratio,amount,options,wind);
      const src=context.createBufferSource(),level=context.createGain();
      const stamp=context.currentTime+(options.delay||0);
      src.buffer=info.b;src.playbackRate.value=ratio;
      if(wind){
        src.loop=true;src.loopStart=info.st;src.loopEnd=info.end;
      }
      level.gain.value=amount;
      src.connect(level).connect(analyser);
      const v={
        bend(next){
          const now=context.currentTime;
          src.playbackRate.cancelScheduledValues(now);
          src.playbackRate.setTargetAtTime(next,now,name==='bow'?.025:.005);
        },
        stop(release=.05,minTime=0){
          // Keep a voice scheduled for a future stop reachable until onended.
          // A later stop request may need to cut its release or a delayed hit.
          if(!voices.has(v))return;
          const now=context.currentTime;
          const stopAt=Math.max(now,stamp+minTime);
          if(!minTime&&stamp>now){src.stop(now);return}
          level.gain.cancelScheduledValues(stopAt);
          level.gain.setTargetAtTime(0,stopAt,release*.25);
          src.stop(stopAt+release*1.65);
        }
      };
      voices.add(v);
      src.onended=()=>{voices.delete(v);src.disconnect();level.disconnect()};
      src.start(stamp);
      if(options.duration)v.stop(options.release||.115,options.duration);
      return v;
    }
    function begin(info){
      if(expired()||performance.now()-start>2900)return;
      main=pluck(info,rate,volume);
      if(context&&isDrum&&index===3)pluck(info,rate*1.042,volume*.76,{delay:.109});
      if(closed){if(wind)main?.stop(.15,.31);return}
      // A listening question uses only an isolated attack. Neither the key
      // nor its companion drawing may light up and give away the answer.
      if(blind)return;
      if(key==='snow'){
        repeatId=setTimeout(()=>{
          const harmonic=high=>{
            if(closed||expired())return;
            main?.stop(.12);
            pluck(high,174.614/878*scale[index],volume*.92,{name:'harmonic',duration:1.22,release:.42});
            pulse(index,.54);
          };
          if(context)buffer('harmonic').then(harmonic).catch(()=>{});
          else harmonic();
        },480);
      }else if(key==='lantern'||key==='dunes'){
        const wheel=key==='lantern',seq=wheel?[1,.78,.82,.73,.9]:[1,.8];
        const cycle=wheel?[86,91,84,98,93]:[147,156];
        let serial=0;
        const tick=()=>{
          if(closed||expired())return;
          const step=serial++%seq.length;
          pluck(info,rate*(1+.0015*Math.sin(serial*2.4)),volume*seq[step]*.66,
            {duration:wheel?.098:.149,release:wheel?.1:.17});
          pulse(index,.65);
          repeatId=setTimeout(tick,cycle[step]);
        };
        repeatId=setTimeout(tick,wheel?236:272);
      }
    }
    if(!gain){if(!openStudio())report('已静音。轻点音量图标可恢复声音。')}
    else if(!context)begin();
    else buffer(name).then(begin).catch(()=>{if(!expired())report('音色载入失败，请再按一次。')});
    const controller={
      slide(next){
        if(!wind||closed||expired())return false;
        rate=base*scale[next];
        main?.bend(rate);
        return true;
      },
      release(instant=false){
        if(cut)return;
        closed=true;cut=instant;
        clearTimeout(repeatId);
        if(wind||instant)main?.stop(instant?.041:.16,instant?0:.31);
      }
    };
    if(wind)solo=controller;
    return controller;
  }
  // A field recording can be heard on its own, or softly under the score.
  const trackUrl=()=>scene.key==='spring'?path+'spring.mp3':root+'audio/'+scene.key+'.mp3';
  const airUrl=()=>root+'audio/'+scene.key+'-air.mp3';
  const choice=(el,on)=>{
    el.setAttribute('aria-pressed',String(on));
    el.classList.toggle('is-chosen',!!on);
  };
  function setGain(value){
    gain=clamp(value);
    if(gain>0)prevGain=gain;
    mix();
    if(!volume)return;
    volume.value=Math.round(gain*100);volume.style.setProperty('--progress',volume.value+'%');
    const mute=$(controls,'[data-mute]');
    mute.title=gain?'静音':'取消静音';
    mute.setAttribute('aria-label',mute.title);
    mute.setAttribute('aria-pressed',String(!gain));
    lab?.volume(gain);
  }
  function progress(){
    if(!seek)return;
    const t=track.currentTime||0;
    const duration=(Number.isFinite(track.duration)&&track.duration)||scene.duration;
    seek.max=duration;seek.value=t;
    seek.style.setProperty('--progress',clamp(t/duration)*100+'%');
    seek.setAttribute('aria-valuetext',time(t)+' / '+time(duration));
    $(controls,'[data-time]').textContent=time(t);
    $(controls,'[data-end]').textContent=time(duration);
  }
  function compactPlayer(){
    if(nowPlaying)nowPlaying.hidden=expanded||bankVisible||openStudio()||(!airOn&&(stageVisible||!initiated||track.ended));
  }
  function updatePlay(){
    audioOn=!track.paused&&!track.ended;
    airOn=!field.paused&&!field.ended;
    for(const button of activations){
      const label=audioOn?'暂停配乐':track.ended?'重新聆听':track.currentTime>0?'继续聆听':'聆听配乐';
      button.title=label+'《'+scene.name+'》';button.setAttribute('aria-label',button.title);
      button.classList.toggle('is-sounding',audioOn);
      const name=$(button,'[data-play-label]');
      if(name)name.textContent=label;
    }
    for(const node of [panel,nowPlaying,launch,stage])node?.classList.toggle('music-on',audioOn||airOn);
    if(panel){
      panel.querySelectorAll('[data-air]').forEach(b=>{
        choice(b,airOn);
        b.setAttribute('aria-label',scene.air);
        b.title=(airOn?'关闭':'开启')+scene.air+'声效';
        $(b,'span').textContent=scene.air;
      });
      panel.querySelectorAll('[data-next-track]').forEach(b=>choice(b,autoNext));
    }
    if(nowPlaying){
      const showScroll=$(nowPlaying,'[data-show]');
      $(showScroll,'span').textContent=scene.name;
      showScroll.setAttribute('aria-label',scene.name+'，打开画卷');
    }
    mix();progress();compactPlayer();requestFrame(true);
  }
  function ensureTrack(){
    if(track.getAttribute('src')!==trackUrl()||track.error)track.src=trackUrl();
  }
  function hear(media,manual=true){
    unlock();
    if(manual&&!gain)setGain(prevGain);
    if(media===track){
      initiated=true;
      ensureTrack();
    }else if(field.getAttribute('src')!==airUrl()||field.error)field.src=airUrl();
    if(media.ended)media.currentTime=0;
    const key=scene.key;
    report('');
    media.play().then(()=>updatePlay()).catch(e=>{
      if(e.name==='AbortError'||scene.key!==key)return;
      updatePlay();
      if(!visibleHere()&&stageVisible&&stage)show($(stage,'[data-play]'));
      report(e.name==='NotAllowedError'?'浏览器暂停了声音，轻点播放即可继续。':'声音暂时无法载入，请稍后重试。');
    });
    updatePlay();
  }
  function togglePlay(){
    construct();
    if(audioOn)track.pause();else {stopSequence();hear(track)}
  }
  function toggleField(){
    if(airOn)field.pause();else hear(field);
    updatePlay();
  }
  for(const evt of ['play','pause','ended','playing','error']){
    track.addEventListener(evt,updatePlay);field.addEventListener(evt,updatePlay);
  }
  track.addEventListener('ended',()=>{
    if(autoNext&&!openStudio())travel(chapter+1,true);
  });
  for(const evt of ['timeupdate','durationchange','loadedmetadata','seeked'])track.addEventListener(evt,progress);
  function playbackButton(btn) {
    btn.addEventListener('click',togglePlay);
    activations.add(btn);
  }
  function watch(el,callback) {
    if (!('IntersectionObserver' in window)) { callback(true); return; }
    const observer = new IntersectionObserver(entries => {
      callback(entries[0].isIntersecting);
    },{threshold:0});
    observer.observe(el);
  }
  function visuals(){
    if(panel){
      const toggle=$(panel,'[data-motion]');
      $(toggle,'span').textContent=animated?'静止画面':'开启动效';
      choice(toggle,!animated);
    }
    for(const n of [panel,stage,launch,nowPlaying])n?.classList.toggle('still',!animated);
    lab?.motion(animated);
    requestFrame(true);
  }
  motion?.addEventListener?.('change',()=>{animated=!motion.matches;visuals()});
  function assignKeys(group){
    const bank=labels(scene.key),isDrum=scene.key==='dragon';
    const names=scene.key==='snow'?['F','G','A','C','D']:['D','E','F♯','A','B'];
    group.setAttribute('aria-label',scene.instrument+'，'+(isDrum?'五种敲击音色':'五声音阶')+'，可用数字键 1、2、3、5、6');
    const buttons=Array.from(group.querySelectorAll('button'));
    buttons.forEach((b,i)=>{
      b.setAttribute('aria-keyshortcuts',String(pitches[i]));
      b.setAttribute('aria-label',bank[i]+' '+pitches[i]+(isDrum?'':'，'+names[i]));
      $(b,'span').textContent=bank[i];$(b,'small').textContent=pitches[i];
    });
    return buttons;
  }
  const keyHTML=()=>pitches.map(()=>'<button type="button"><span></span><small></small></button>').join('');
  const point={x:.54,y:.5,active:false};
  function pulse(index,strength=1){
    const born=performance.now();
    const token=String(++noteCount);
    const key=keys[index];key.dataset.strike=token;
    setTimeout(()=>{if(key.dataset.strike===token)delete key.dataset.strike},480);
    touches[index]=Math.min(1,touches[index]+strength);
    ripples.push({index,born});
    if(ripples.length>12)ripples.shift();
    lastTouch=born;
    lab?.flash(index,strength);
    requestFrame(true);
  }
  function beginGesture(id,index,location=null,previous=-1,velocity=1,demo=false){
    if(index<0||index>4)return;
    if(!demo&&transport)stopSequence();
    unlock();
    const last=hands.get(id);
    let v;
    if(last&&connects(previous,index)&&last.voice?.slide(index)){
      v=last.voice;lab?.release(last);
    }else{
      endGesture(id,monophonic()&&previous>=0);
      v=noteOn(index,velocity,previous);
    }
    const stamp=performance.now();
    const showPoint=location?.painting;
    const hit={
      index,location,stamp,demo,velocity,from:previous,voice:v,
      end(instant=false){
        v.release(instant);
        lab?.release(hit);
        requestFrame(true);
      }
    };
    hands.set(id,hit);
    pulse(index,velocity);
    if(!openStudio()){
      const x=showPoint?location.x:.19+.155*index;
      const y=showPoint?location.y:.57;
      if(painting?.key===scene.key)painting.unit.press?.({x,y,index,time:sceneTime,velocity});
    }else lab?.strike(hit);
    return hit;
  }
  function endGesture(id,instant=false){
    const current=hands.get(id);
    if(current){
      hands.delete(id);
      current.end(instant);
    }
  }
  // A pass across the five buttons works like a glissando. The full painting
  // leaves vertical swipes free to scroll. A tap, not a scroll, starts a note.
  function touchSurface(el,hitTest,{painting=false,keyboard=false}={}){
    const points=new Map();
    // Horizontal strokes belong to the instrument or scroll. Let vertical
    // pans and pinch zoom pass through. A native fling can otherwise eat the
    // next tap on a control even when the page itself hasn't moved.
    let origin;
    el.addEventListener('touchstart',e=>{
      const t=e.touches[0];
      origin=e.touches.length===1?{x:t.clientX,y:t.clientY}:null;
    },{passive:true});
    el.addEventListener('touchmove',e=>{
      if(!origin||!e.cancelable||e.touches.length!==1)return;
      const t=e.touches[0],dx=Math.abs(t.clientX-origin.x),dy=Math.abs(t.clientY-origin.y);
      if(dx>6&&dx>1.4*dy)e.preventDefault();
    },{passive:false});
    function coords(e){
      const r=el.getBoundingClientRect();
      if(!r.width||!r.height)return {x:0,y:0,index:-1};
      const x=(e.clientX-r.left)/r.width,y=(e.clientY-r.top)/r.height;
      const valid=x>=0&&x<=1&&y>=-.08&&y<=1.08;
      return {x:clamp(x),y:clamp(y),painting,index:valid?hitTest(clamp(x),clamp(y)):-1};
    }
    function strike(e,pos,last=-1){
      if(pos.index<0)return;
      const id='p'+e.pointerId;
      // Preserve the intermediate strings when a fast sweep skips a pointer sample.
      if(['spring','snow'].includes(scene.key)&&last>=0&&Math.abs(last-pos.index)>1){
        const dir=pos.index>last?1:-1;
        for(let j=last+dir;j!==pos.index;j+=dir){
          beginGesture(id,j,{...pos,x:(j+.5)/5},-1,.72);
        }
      }
      const speed=e.pointerType==='pen'?clamp(.64+e.pressure*.48,.65,1.06):1;
      beginGesture(id,pos.index,keyboard?null:pos,last,speed);
    }
    el.addEventListener('pointerdown',e=>{
      if(e.button!==0)return;
      if(painting&&!$(panel,'.ink-tools').hidden){dismissTools();return}
      const pos=coords(e);
      const pt={pos,x:e.clientX,y:e.clientY,epoch:noteEpoch,index:pos.index,played:false,turn:false};
      points.set(e.pointerId,pt);
      if(e.pointerType==='mouse'&&keyboard)el.querySelectorAll('button')[pos.index]?.focus({preventScroll:true});
      el.setPointerCapture?.(e.pointerId);
      if(painting)Object.assign(point,{x:pos.x,y:pos.y,active:true});
      if(painting&&e.pointerType==='touch'){
        unlock();
        pt.timer=setTimeout(()=>{
          if(points.has(e.pointerId)&&!pt.turn&&pt.epoch===noteEpoch){pt.played=true;strike(e,pos)}
        },115);
      }else{
        pt.played=true;strike(e,pos);
      }
    });
    el.addEventListener('pointermove',e=>{
      const pt=points.get(e.pointerId);
      if(!pt||pt.epoch!==noteEpoch||pt.turn)return;
      const pos=coords(e);
      if(painting)Object.assign(point,{x:pos.x,y:pos.y,active:true});
      const last=pt.index;
      if(!pt.played){
        const x=Math.abs(e.clientX-pt.x),y=Math.abs(e.clientY-pt.y);
        if(y>8&&y>x){clearTimeout(pt.timer);return}
        if(x<13)return;
        if(painting&&x>y*1.45&&points.size===1){
          // A quick horizontal sweep changes the scroll. A slow gesture
          // (or a sweep on the buttons) retains the original musical gesture.
          clearTimeout(pt.timer);pt.turn=true;return;
        }
        clearTimeout(pt.timer);pt.played=true;strike(e,pt.pos);
      }
      if(pos.index===last)return;
      if(pos.index>=0)strike(e,pos,last);
      else endGesture('p'+e.pointerId);
      pt.index=pos.index;
    });
    for(const evt of ['pointerup','lostpointercapture','pointercancel']){
      el.addEventListener(evt,e=>{
        const pt=points.get(e.pointerId);if(!pt)return;
        points.delete(e.pointerId);clearTimeout(pt.timer);
        if(evt==='pointerup'&&!pt.played&&pt.epoch===noteEpoch){
          const dx=e.clientX-pt.x,dy=e.clientY-pt.y;
          if(pt.turn&&Math.abs(dx)>clamp(el.clientWidth*.14,38,108)&&Math.abs(dx)>Math.abs(dy)*1.45){
            travel(chapter+(dx<0?1:-1));
          }else if(Math.abs(dy)<11&&Math.abs(dx)<32)strike(e,pt.pos);
        }
        endGesture('p'+e.pointerId);
        if(painting&&!points.size)point.active=false;
      });
    }
    if(keyboard)Array.from(el.querySelectorAll('button')).forEach((button,index)=>{
      button.addEventListener('click',e=>{
        if(!e.detail||!window.PointerEvent){
          const id='click'+index;beginGesture(id,index);endGesture(id);
        }
      });
    });
  }
  const hitStrip=x=>clamp(Math.floor(5*x),0,4);
  document.addEventListener('keydown',e=>{
    if(!panel||!visibleHere()||picker?.open||e.altKey||e.ctrlKey||e.metaKey||e.isComposing||e.repeat)return;
    if(e.target.matches('input,textarea,select,[contenteditable=true]'))return;
    if((openStudio()&&!lab.canPlay())||(!openStudio()&&!$(panel,'.ink-tools').hidden))return;
    if(!openStudio()&&!expanded&&!panel.contains(e.target)){
      if(e.target!==document.body||!deck||bankRatio<.52)return;
    }
    const i=pitches.indexOf(Number(e.key));
    if(i<0)return;
    e.preventDefault();beginGesture('k'+e.key,i);
  });
  document.addEventListener('keyup',e=>endGesture('k'+e.key));
  window.addEventListener('blur',()=>{point.active=false;silence();lab?.blur()});
  function shareURL(key=scene.key){
    const url=new URL('/scores/',location.origin);
    url.searchParams.set('scene',key);url.hash='listen';
    return url.href;
  }

  const drawings={
    gallery:'M3 5h4v14H3zM10 3.5h4v17h-4zM17 5h4v14h-4z',
    studio:'M3 16.5c4-11 10-11 18-10M3 20c5-10 10-10 18-10M8 21c3-5.5 7-7.5 13-7.4M2.5 11.5Q8 3 17 3.3',
    settings:'M3 6h6m4 0h8M3 12h11m4 0h3M3 18h2m4 0h12M9 4v4m9 2v4M5 16v4',
    eye:'M2 12Q12-2 22 12Q12 26 2 12ZM15.25 12a3.25 3.25 0 1 1-6.5 0 3.25 3.25 0 0 1 6.5 0',
    link:'M9 14.8 15 9M7.6 10l-3.1 3.1a4.65 4.65 0 0 0 6.6 6.6l3.1-3.1m2.1-2.4 3.1-3.1a4.65 4.65 0 0 0-6.6-6.6L9.7 7.6',
    air:'M3 9h11a3 3 0 1 0-3-3M3 13h16a2.3 2.3 0 1 1-2.25 2.35M4 17h6a2.1 2.1 0 1 1-2.1 2.1',
    tour:'M4 8h15l-3-3M20 16H5l3 3',
    prev:'M15.5 4.5 8 12l7.5 7.5',
    next:'m8.5 4.5 7.5 7.5-7.5 7.5',
    motion:'M4 17.5 10 9l3.5 4.6L16 10l5 7.5H4ZM17 6a2 2 0 1 1-4 0 2 2 0 0 1 4 0',
    sound:'M2 11v2m4-5v8m4-13v18m4-16v14m4-10v6m4-5v4',
    back:'M4 12h16M11 5l-7 7 7 7'
  };
  const icon=k=>svg('<path d="'+drawings[k]+'"/>');
  const button=(attr,html,label='')=>'<button type="button" data-'+attr+(label?' title="'+label+'" aria-label="'+label+'"':'')+'>'+html+'</button>';
  const volumeIcon=svg('<path d="m4 9 4 0 5-4v14l-5-4H4z"/><path class="on" d="M16 9q3 3 0 6m3-9q5 6 0 12"/><path class="off" d="m17 10 4 4m0-4-4 4"/>');
  const cue=(action,symbol,text)=>button(action,icon(symbol)+'<span>'+text+'</span>');
  const seal=['壹','贰','叁','肆','伍','陆','柒'];
  let picker,bankRatio=0,lessonLoad=0;
  function dismissTools(){
    const drawer=$(panel,'.ink-tools');
    if(drawer.hidden)return;
    drawer.hidden=true;
    $(panel,'[data-settings]').setAttribute('aria-expanded','false');
  }
  function cleanView(value){
    blank=value;
    if(value)dismissTools();
    const main=$(panel,'.ink-composition');
    const reveal=$(panel,'[data-reveal]');
    main.inert=value;
    panel.classList.toggle('plain-art',value);
    reveal.hidden=!value;
    if(value)reveal.focus({preventScroll:true});
    else $(panel,'[data-settings]').focus({preventScroll:true});
    requestFrame(true);
  }
  async function share(){
    const url=shareURL();
    try{
      await navigator.clipboard.writeText(url);
      report('《'+scene.name+'》的链接已复制。');
      dismissTools();
    }catch{
      const link=$(panel,'.ink-tools input');
      link.hidden=false;link.value=url;link.focus();link.select();
      report('已选中本景链接，可复制分享。');
    }
  }
  function refreshKey(){
    panel.dataset.scene=scene.key;panel.dataset.tone=scene.ink;
    $(panel,'[data-name]').textContent=scene.name;
    $(panel,'[data-seal]').textContent=seal[chapter];
    $(panel,'[data-instrument]').textContent=scene.instrument;
    $(panel,'[data-hint]').textContent=scene.hint;
    $(panel,'[data-trick]').textContent=scene.trick;
    $(panel,'[data-alt]').textContent=scene.alt;
    $(panel,'[data-learn] span').textContent='学'+scene.instrument;
    $(panel,'[data-learn]').title='打开'+scene.instrument+'试奏与跟练';
    for(const [direction,delta] of [['prev',-1],['next',1]]){
      const item=offset(chapter,delta);
      const b=$(panel,'[data-'+direction+']');
      $(b,'span').textContent=item.name;
      b.title=(delta<0?'上一景':'下一景')+'，'+item.name;
      b.setAttribute('aria-label',b.title);
    }
    $(panel,'.ink-tools input').hidden=true;
    keys=assignKeys($(panel,'.ink-keyboard'));
    modal.setAttribute('aria-label','声游七境 · '+scene.name);
    if(deck)deck.dataset.scene=scene.key;
    updatePlay();
  }
  function travel(to,continuing=false){
    const next=(to+chapters.length)%chapters.length;
    if(next===chapter&&painting?.key===scene.key)return;
    const music=audioOn||continuing,bed=airOn;
    const old=scene;
    panel.dataset.turn=to<chapter?'prev':'next';
    silence();lessonLoad++;point.active=false;
    chapter=next;scene=chapters[chapter];sceneTime=0;
    touches.fill(0);ripples.length=0;spectrum.fill(0);
    for(const k of keys)delete k.dataset.strike;
    for(const a of [track,field]){
      a.pause();
      if(a.hasAttribute('src')){a.removeAttribute('src');a.load()}
    }
    report('');dismissTools();refreshKey();
    if(deck&&(location.hash==='#listen'||lookup(urlKey())!==-1)){
      const here=new URL(location.href);
      here.searchParams.set('scene',scene.key);
      history.replaceState(history.state,'',here);
    }
    sizes.clear();
    if(visibleHere())loadPainting();
    if(music)hear(track,false);
    if(bed)hear(field,false);
    if(context&&old.key!==scene.key&&visibleHere())prime().catch(()=>{});
    requestFrame(true);
  }
  function choose(){
    if(!picker){
      picker=make('dialog','scroll-picker',
        '<div class="scroll-room"><header><div><h2 id="seven-title">声游七境</h2><p>选一幅画，试一件乐器</p></div>'+
        button('leave',close,'返回画卷')+'</header><div class="room-views">'+
        chapters.map((c,i)=>'<button type="button" data-page="'+i+'">'+
        '<img src="'+root+'views/'+c.key+'.webp'+version+'" alt="" width="368" height="848">'+
        '<span class="room-seal">'+seal[i]+'</span><b>'+c.name+'</b><span class="room-part">'+c.instrument+'</span></button>').join('')+
        '</div><footer>'+cue('next-track','tour','七景连播')+'<small>网站配乐及环境声由 Sound 生成</small></footer></div>');
      picker.setAttribute('aria-labelledby','seven-title');
      document.body.append(picker);
      $(picker,'[data-leave]').addEventListener('click',()=>picker.close());
      $(picker,'[data-next-track]').addEventListener('click',e=>{
        autoNext=!autoNext;choice(e.currentTarget,autoNext);updatePlay();
      });
      picker.addEventListener('click',e=>{
        const b=e.target.closest('[data-page]');
        if(b){picker.close();travel(Number(b.dataset.page))}
      });
      picker.addEventListener('close',()=>{
        document.documentElement.classList.remove('rooms-open');
        $(panel,'[data-gallery]').focus({preventScroll:true});requestFrame(true);
      });
      picker.addEventListener('keydown',e=>{
        const b=e.target.closest('[data-page]');
        if(!b||!['ArrowRight','ArrowDown','ArrowLeft','ArrowUp'].includes(e.key))return;
        e.preventDefault();
        const delta=['ArrowRight','ArrowDown'].includes(e.key)?1:-1;
        $(picker,'[data-page="'+((Number(b.dataset.page)+delta+chapters.length)%chapters.length)+'"]').focus();
      });
    }
    silence();dismissTools();
    choice($(picker,'[data-next-track]'),autoNext);
    picker.querySelectorAll('[data-page]').forEach((b,i)=>b.setAttribute('aria-current',String(i===chapter)));
    document.documentElement.classList.add('rooms-open');
    picker.showModal();
    $(picker,'[aria-current=true]').focus({preventScroll:true});
    picker.scrollTop=0;
  }
  // A take contains button presses only. This transport is also used for
  // teaching demonstrations, so the instrument, score and sounds stay together.
  let transport=null;
  function stopSequence(){
    if(!transport)return;
    const job=transport;transport=null;
    for(const timer of job.timers)clearTimeout(timer);
    for(const id of job.playing)endGesture(id,true);
    damp();
    job.onEnd?.(false);
  }
  async function perform(events,{blind=false,onStep,onEnd}={}){
    stopSequence();unlock();
    if(!gain)setGain(prevGain);
    const job={timers:[],playing:new Set(),onEnd};
    transport=job;
    try{await prime()}catch{
      if(transport===job){stopSequence();return false}
      return;
    }
    if(transport!==job)return;
    let duration=0;
    const later=(ms,fn)=>job.timers.push(setTimeout(()=>{
      if(transport===job&&!document.hidden)fn();
    },ms));
    events.forEach(({index,at,length,velocity=1,from=-1},pos)=>{
      const id=monophonic()?'bow':'d'+pos;
      const next=events[pos+1];
      const joined=next&&connects(next.from,next.index)&&next.from===index;
      const off=at+length;
      duration=Math.max(duration,off);
      later(at,()=>{
        job.playing.add(id);
        if(blind){
          const v=noteOn(index,velocity,from,true);
          hands.set(id,{end:instant=>v.release(instant)});
        }else beginGesture(id,index,null,from,velocity,true);
        onStep?.(pos);
      });
      if(!joined){
        const stop=monophonic()&&next?Math.min(off,next.at):off;
        later(stop,()=>{job.playing.delete(id);endGesture(id)});
      }
    });
    later(duration+280,()=>{
      transport=null;onEnd?.(true);
    });
    return true;
  }
  async function replayInView(events){
    const guard=$(panel,'[data-playback-stop]');
    guard.hidden=false;
    const ok=await perform(events,{onEnd:()=>{guard.hidden=true}});
    if(ok===false)report('未能开始回听，请检查网络后再试。');
  }
  async function learn(mode='free',silent=false){
    const b=$(panel,'[data-learn]'),token=++lessonLoad;
    dismissTools();
    if(!silent){unlock();prime().catch(()=>{})}
    b.setAttribute('aria-busy','true');
    try{
      await loadJS('atelier');
      if(token!==lessonLoad||!visibleHere())return;
      if(!lab){
        lab=window.GuoyueAtelier({
          root,version,chapters,artwork,icon,svg,button,make,close,play,volumeIcon,$,clamp,
          touchSurface,hitStrip,keyHTML,assignKeys,labels,pitches,shareURL,
          wake:()=>{unlock();return prime()},
          perform,stopSequence,silence,setGain,volume:()=>gain,
          change:to=>travel(to),replayInView,
          close:()=>{
            if(deck&&location.hash==='#listen'){
              const here=new URL(location.href);
              if(here.searchParams.has('study')){
                here.searchParams.delete('study');history.replaceState(history.state,'',here);
              }
              if(!expanded)deck.scrollIntoView({block:'start',behavior:'instant'});
            }
            compactPlayer();
            if(b.isConnected)b.focus({preventScroll:true});
            requestFrame(true);
          }
        });
      }
      if(audioOn)track.pause();
      if(airOn)field.pause();
      silence();lab.show(chapter,animated,mode);compactPlayer();
    }catch(e){
      report('暂时无法打开乐器，请稍后再试。');
    }finally{b.removeAttribute('aria-busy')}
  }

  function construct(){
    if(panel)return;
    const airCue=cue('air','air','景声');
    const roamCue=cue('next-track','tour','连播');
    panel=make('section','ink-concert',
      '<div class="ink-sheet"><div class="ink-wash" aria-hidden="true"></div><div class="ink-field" aria-hidden="true"></div>'+
      '<canvas class="ink-water" aria-hidden="true"></canvas>'+
      '<div class="ink-composition"><div class="ink-title">'+
      '<div class="ink-chapter"><span data-seal></span><span>声游七境</span><i></i><span data-instrument></span></div>'+
      '<h2 data-name id="spring-hill" aria-live="polite"></h2>'+
      '<p data-hint></p><span class="sr-only" data-alt></span></div>'+
      '<div class="ink-corner">'+cue('gallery','gallery','选景')+cue('learn','studio','试奏')+
      button('settings',icon('settings'),'声音与画面设置')+button('zoom',expand,'展开画卷')+'</div>'+
      '<div class="ink-tools" role="group" aria-label="声音与画面设置" hidden>'+
      airCue+cue('next-track','tour','七景连播')+cue('motion','motion','静止画面')+cue('clear','eye','只看画面')+
      cue('share','link','复制本景链接')+'<input aria-label="本景链接" readonly hidden>'+
      '<a href="/scores/about/#sound">声音与画作说明</a></div>'+
      '<div class="ink-turn">'+cue('prev','prev','上一景')+cue('next','next','下一景')+'</div>'+
      '<div class="ink-keyboard" role="group">'+keyHTML()+'</div>'+
      '<div class="ink-controls">'+button('play',play)+
      '<div class="ink-credit"><span data-trick></span><small>网站配乐 · Sound 生成</small></div>'+
      '<time data-time>0:00</time><input type="range" data-seek aria-label="配乐播放进度" min="0" max="68" step=".1" value="0"><time data-end></time>'+
      airCue+roamCue+button('mute',volumeIcon,'静音')+
      '<input type="range" data-volume aria-label="音量" min="0" max="100" value="68"></div></div>'+
      button('reveal',icon('eye'),'显示演奏与选景按钮')+
      '<p role="status" class="music-message" hidden></p><div class="ink-wait" role="status" hidden>展卷中…</div>'+
      button('retry','重新载入画面')+button('playback-stop',bars+'停止回听')+'</div>');
    panel.setAttribute('aria-labelledby','spring-hill');panel.tabIndex=-1;
    surface=$(panel,'.ink-water');controls=$(panel,'.ink-controls');
    handle=$(panel,'[data-zoom]');seek=$(controls,'[data-seek]');
    volume=$(controls,'[data-volume]');live=$(panel,'.music-message');
    $(panel,'[data-reveal]').hidden=true;
    $(panel,'[data-retry]').hidden=true;
    playbackButton($(controls,'[data-play]'));
    const on=(selector,callback)=>panel.querySelectorAll('['+selector+']').forEach(b=>b.addEventListener('click',callback));
    on('data-mute',()=>setGain(gain?0:prevGain));
    volume.addEventListener('input',()=>setGain(volume.valueAsNumber/100));
    seek.addEventListener('input',()=>{
      ensureTrack();const t=seek.valueAsNumber;
      if(!track.readyState)track.preload='metadata';
      track.currentTime=t;progress();requestFrame(true);
    });
    handle.addEventListener('click',()=>expanded?modal.close():show(handle));
    on('data-motion',()=>{animated=!animated;visuals()});
    on('data-air',toggleField);
    on('data-next-track',()=>{
      autoNext=!autoNext;updatePlay();
      report(autoNext?'配乐播完后，将游览下一景。':'本景配乐将在曲终时停下。');
    });
    $(panel,'[data-playback-stop]').hidden=true;
    on('data-playback-stop',silence);
    on('data-learn',()=>learn());on('data-gallery',choose);
    on('data-clear',()=>cleanView(true));
    on('data-reveal',()=>cleanView(false));
    on('data-prev',()=>travel(chapter-1));on('data-next',()=>travel(chapter+1));
    on('data-retry',()=>{failedJob='';loadPainting()});
    on('data-share',share);
    const tools=$(panel,'.ink-tools'),settings=$(panel,'[data-settings]');
    settings.setAttribute('aria-expanded','false');
    settings.addEventListener('click',()=>{
      tools.hidden=!tools.hidden;
      settings.setAttribute('aria-expanded',String(!tools.hidden));
      if(!tools.hidden)$(tools,'button').focus({preventScroll:true});
    });
    document.addEventListener('pointerdown',e=>{
      if(!tools.hidden&&!tools.contains(e.target)&&!settings.contains(e.target))dismissTools();
    });
    panel.addEventListener('focusout',e=>{
      if(e.relatedTarget&&!tools.hidden&&!tools.contains(e.relatedTarget)&&e.relatedTarget!==settings)dismissTools();
    });
    panel.addEventListener('keydown',e=>{
      if(e.altKey||e.metaKey||e.ctrlKey)return;
      if(e.key==='Escape'&&(blank||!tools.hidden)){
        e.preventDefault();
        if(blank)cleanView(false);
        else {dismissTools();settings.focus({preventScroll:true})}
      }
      if(e.target.matches('input')||!tools.hidden||blank)return;
      if(['ArrowLeft','ArrowRight'].includes(e.key)){e.preventDefault();travel(chapter+(e.key==='ArrowRight'?1:-1))}
    });
    touchSurface($(panel,'.ink-keyboard'),hitStrip,{keyboard:true});
    touchSurface($(panel,'.ink-field'),hitStrip,{painting:true});

    modal=make('dialog','ink-modal');
    modal.addEventListener('cancel',e=>{
      if(blank){e.preventDefault();cleanView(false)}
      else if(!tools.hidden){e.preventDefault();dismissTools();settings.focus({preventScroll:true})}
    });
    modal.addEventListener('close',()=>{
      expanded=false;lessonLoad++;silence();dismissTools();point.active=false;
      if(blank)cleanView(false);
      document.documentElement.classList.remove('scroll-open');
      panel.classList.remove('is-expanded');handle.innerHTML=expand;
      handle.setAttribute('aria-label','展开画卷');handle.title='展开画卷';
      if(deck){
        deck.append(panel);
        if(trigger===handle&&location.hash==='#listen')deck.scrollIntoView({block:'start',behavior:'instant'});
      }else panel.remove();
      sizes.clear();updatePlay();
      if(trigger?.isConnected&&!trigger.hidden&&!trigger.closest('[hidden]'))trigger.focus({preventScroll:true});
      else launch?.focus({preventScroll:true});
    });
    document.body.append(modal);
    nowPlaying=make('div','music-strip',button('play',play)+
      button('show',bars+'<span></span>','打开声游七境')+button('stop',close,'停止所有声音并关闭播放器'));
    nowPlaying.hidden=true;document.body.append(nowPlaying);
    playbackButton($(nowPlaying,'[data-play]'));
    $(nowPlaying,'[data-show]').addEventListener('click',e=>show(e.currentTarget));
    $(nowPlaying,'[data-stop]').addEventListener('click',()=>{
      initiated=false;track.pause();field.pause();
      track.currentTime=0;field.currentTime=0;silence();updatePlay();
    });
    if(deck){
      deck.append(panel);
      if('IntersectionObserver' in window){
        const io=new IntersectionObserver(entries=>{
          const info=entries.at(-1);bankRatio=info.intersectionRatio;
          bankVisible=info.isIntersecting;
          if(bankVisible)loadPainting();
          else if(!expanded&&!openStudio()&&transport)stopSequence();
          compactPlayer();requestFrame(true);
        },{threshold:[0,.12,.52,.75,1]});
        io.observe(deck);
      }else{bankVisible=true;bankRatio=1}
    }
    observeCanvas(surface);refreshKey();setGain(gain);visuals();
  }
  function show(opener){
    construct();
    if(typeof modal.showModal!=='function'){
      (deck||document.body).append(panel);bankVisible=true;
      panel.scrollIntoView({block:'center'});loadPainting();
      return;
    }
    trigger=opener;expanded=true;
    panel.classList.add('is-expanded');modal.append(panel);
    handle.innerHTML=close;handle.title='收起画卷';handle.setAttribute('aria-label','收起画卷');
    document.documentElement.classList.add('scroll-open');
    modal.showModal();handle.focus({preventScroll:true});
    sizes.clear();loadPainting();
    compactPlayer();requestFrame(true);
  }
  const head = document.querySelector('.stage-strings');
  const pointer = {x:-1,y:0,force:0};
  const sizes = new Map();
  let frame=0, previous=0, dirty=false, rms=0, bass=0, air=0, lastPeak=0;
  const resize = 'ResizeObserver' in window ? new ResizeObserver(()=>{sizes.clear(); requestFrame(true);}) : null;
  function observeCanvas(canvas) {
    resize?.observe(canvas);
    if (!resize) window.addEventListener('resize',()=>{sizes.clear();requestFrame(true);});
  }
  function prepare(canvas) {
    if (!sizes.has(canvas)) {
      const {width:w,height:h}=canvas.getBoundingClientRect();
      if (!w||!h) return;
      const scale = Math.min(window.devicePixelRatio||1,1.75,2250/w,1630/h);
      canvas.width=Math.ceil(w*scale); canvas.height=Math.ceil(h*scale);
      const pen=canvas.getContext('2d');
      if (!pen) return;
      pen.setTransform(scale,0,0,scale,0,0);
      pen.lineCap='round';pen.lineJoin='round';
      sizes.set(canvas,{w,h,pen});
    }
    const {w,h,pen}=sizes.get(canvas);
    pen.clearRect(0,0,w,h);
    return sizes.get(canvas);
  }
  function requestFrame(force=false) {
    dirty ||= force;
    if (!frame&&!document.hidden) frame=requestAnimationFrame(draw);
  }
  function readSound() {
    const listening=analyser&&(audioOn||airOn||voices.size>0)&&gain>0;
    let level=0;
    if (listening) {
      analyser.getByteFrequencyData(energy);
      analyser.getByteTimeDomainData(envelope);
      for(let j=0;j<envelope.length;j+=4)level+=((envelope[j]-128)/128)**2;
    }
    const average=(from,to)=>{
      if(!listening) return 0;
      const bin=analyser.fftSize/context.sampleRate;
      const low=Math.round(from*bin),high=Math.max(low+1,Math.round(to*bin));
      let sum=0;
      for(let i=low;i<high;i++)sum+=energy[i]/255;
      return sum/(high-low);
    };
    const intensity=listening?clamp(Math.sqrt(level*4/envelope.length)*6):0;
    rms+= (intensity-rms)*(intensity>rms? .6:.15);
    bass+= (average(65,240)-bass)*.24;
    air+= (average(630,2400)-air)*.3;
    for(let i=0;i<scale.length;i++){
      const hz=({snow:87.31,dunes:146.83,dragon:81}[scene.key]||293.665)*scale[i];
      const strength=average(hz-20,hz+20)*.65+average(hz*2-42,hz*2+42)*.35;
      spectrum[i]+=(strength-spectrum[i])*.37;
    }
  }
  function line(p,points,stroke,width,alpha) {
    p.beginPath();
    for(let j=0;j<points.length;j+=2) {
      if(!j)p.moveTo(points[j],points[j+1]);else p.lineTo(points[j],points[j+1]);
    }
    p.strokeStyle=stroke;p.lineWidth=width;p.globalAlpha=clamp(alpha);
    p.stroke();
  }
  function spot(p,x,y,r,alpha,color='#ffe9b7') {
    p.beginPath();p.arc(x,y,r,0,Math.PI*2);
    p.fillStyle=color;p.globalAlpha=clamp(alpha);p.fill();
  }
  function mote(p,x,y,r,a) {
    spot(p,x,y,r*4,a*.07);spot(p,x,y,r*1.9,a*.17);
    spot(p,x,y,r,a);
  }
  const PI=Math.PI, sin=Math.sin, cos=Math.cos;
  function bump(x,center,width) {return Math.exp(-(((x-center)/width)**2));}
  function overture(ctx,t){
    const {pen:p,w,h}=ctx;
    const small=w<700;
    const extent = w*(small? .248:.348);
    const count = small?12:24;
    const resolution = Math.max(48,Math.round(extent/3.5));
    for (let side=0; side<2; side++){
      p.save();
      if(side){p.translate(w,0);p.scale(-1,1);}
      const ink=p.createLinearGradient(0,0,extent,0);
      ink.addColorStop(0,'#d3a262be');ink.addColorStop(.48,'#f9dca4');
      ink.addColorStop(.78,'#d1a26da8');ink.addColorStop(1,'#d3a56700');
      const headX = (side?1-pointer.x:pointer.x)*w/extent;
      const tilt = sin(t*.41+side*3);
      for(let pass=0;pass<2;pass++){
        const total=pass?Math.floor(count*.6):count;
        for(let j=0;j<total;j++){
          const u=j/(total-1),row=[];
          for(let i=0;i<=resolution;i++){
            const a=i/resolution,x=extent*a,d=1-a;
            const q=a+.078*(u-.5)+tilt*.018;
            const note=spectrum[side?4-j%3:j%3];
            const peak=side ?
              .71*bump(q,.34,.155)+.52*bump(q,.51,.102)+.27*bump(q,.77,.147)+.3*bump(q,0,.075):
              .36*bump(q,.05,.13)+.57*bump(q,.225,.105)+.87*bump(q,.47,.158)+.29*bump(q,.71,.1);
            const shape=pass ?
              -.13*sin(q*7.1+side*1.9+u*1.05+t*.15)-.1*cos(q*9.7+t*.14)+u*.08:
              -peak*(.77-.62*u)+u*.078+sin(a*9.7+u*4+side+t*.14)*.055;
            const aural=(sin(a*19+u*3-t*2.1)*.059*note-(rms+bass*.43)*peak*.138+air*.09*cos(a*12+t*.47))*d;
            const pull=pointer.force*bump(headX,a,.16)*(.5-pointer.y)*.26;
            const y=h*(.673+shape*(1-a*.47)+d*(.03*tilt+aural-pull)+.023*sin(q*21-t*.13)*d);
            row.push(x,y);
          }
          line(p,row,ink,j===0?1.12:.79,(pass? .22:.34)-.14*u+(j===0? .26:0)+rms*.2);
          if (j===0||j===Math.round(total*.47)){
            for(let n=0;n<3;n++){
              const f=.15+.275*n+.032*j/total+side*.06+.058*pass+.045*sin(t*.34+n+u*2);
              const k=2*Math.round(f*resolution);
              mote(p,row[k],row[k+1],(small? .78:.96)+(pass? .13:.45)+rms,.68+.28*sin(t*1.2+side*3+n*4));
            }
          }
        }
      }
      for(let i=0;i<(small?14:44);i++){
        const x=(.47+.42*sin(i*5.37+side)+.023*sin(t*.36+i))*extent;
        const y=h*(.48+.41*sin(i*19.17+side*8)+.027*cos(t*.53+i));
        spot(p,x,y,.42+(i%3)*.23,(.27+.22*cos(i*1.7+t*.92))*(1-x/extent)+air*.24);
      }
      p.restore();
    }
  }
  function river(ctx,t,now){
    const {pen:p,w,h}=ctx;
    const quiet=w<700;
    if (!ctx.positions) {
      const box=surface.getBoundingClientRect();
      ctx.positions=keys.map(key=>{
        const r=key.getBoundingClientRect();
        return {x:r.left+r.width/2-box.left,y:r.top-box.top};
      });
    }
    const pos=ctx.positions;
    const base=pos[0].y + (quiet?5:9);
    const depth=Math.min(h*(scene.key==='spring'?.112:.068),84);
    const glow=p.createLinearGradient(0,0,w,0);
    glow.addColorStop(0,'#ffcf7030');glow.addColorStop(.25,'#fce8a4');
    glow.addColorStop(.5,'#fff9d7');glow.addColorStop(.75,'#ffd984');glow.addColorStop(1,'#ffcf7030');
    const steps=quiet?108:182,samples=[];
    for (let i=0;i<=steps;i++){
      let u=i/steps,x=u*w,level=0,spark=0;
      for(let n=0;n<5;n++){
        const dist=(x-pos[n].x)/w;
        level+=spectrum[n]**2*bump(dist,0,.086);
      }
      for(const wave of ripples) {
        const elapsed=(now-wave.born)/1000;
        const distance=Math.abs(x-pos[wave.index].x)/w;
        spark+=Math.exp(-elapsed*1.95)*sin(distance*45-elapsed*10)*bump(distance,.26*elapsed,.118);
      }
      const hi=Math.sin(u*9.22-t*.95)*rms*.24-level*.49+spark*.65;
      samples.push([x,u,hi,level]);
    }
    const layers=scene.key==='spring'?(w>640?23:16):10;
    for(let j=0;j<=layers;j++){
      const u=j/layers,row=[];
      for (const [x,k,hi,level] of samples) {
        const f=Math.abs(k-.5)*2;
        const a=sin(k*11.2+u*2.15+t*.37)*.42+sin(k*5.8-u*4.1-t*.42)*.29;
        const contour=sin(k*12.6+2.6*u+t*.52)*f*f*.8 + (u-.63)*(.35+.56*f);
        const y=base+depth*(hi*(1-u*.46)+contour+a*(.57+.49*rms)*(.51+f*f)+cos(k*27+u*2-.7*t)*air*.22+level*u*.06);
        row.push(x,y);
      }
      const bright=j===0||j===layers||j===Math.floor(layers*.56);
      line(p,row,glow,bright?1.06:.71,bright? .6+rms*.24:.18+.09*cos(u*4.1)+rms*.135);
      if(j%5===0) {
        for(let k=0;k<4;k++){
          const i=Math.round(steps*((.38*j+.25*k+.017*t)%1))*2;
          mote(p,row[i],row[i+1],.9+.65*sin(.35*t+k),.71);
        }
      }
    }
    // Concentric wave fronts where a finger or an attack meets the water.
    for(const wave of ripples){
      const t0=(now-wave.born)/2020;
      if(t0>=1||t0<0)continue;
      const center=pos[wave.index];
      const radius=(quiet?w*.31:w*.152)*(1-(1-t0)**2);
      const y=base-h*.062;
      for(let k=0;k<3;k++){
        const rx=radius-8*k;
        if(rx<.6)continue;
        p.beginPath();p.ellipse(center.x,y,rx,rx*.148,0,0,PI*2);
        p.globalAlpha=(1-t0)**2*.88;p.lineWidth=1.35-k*.3;p.strokeStyle='#ffe6a2';p.stroke();
      }
      for(let k=0;k<18;k++){
        const x=center.x+sin(4.52*k)*(.18+.75*cos(k))*radius;
        const rise=h*(.08+.16*sin(k*1.33)**2)*Math.sin(Math.PI*t0);
        mote(p,x,y-rise,1+cos(k*1.57)*.6,(1-t0)*.88);
      }
    }
    if(scene.key==='spring')for(let j=0;j<(quiet?34:72);j++){
      const x=w*(.5+.48*cos(j*72.063)+.019*cos(t*.24+j*.1));
      const y=h*(.49+.297*cos(j*19.72)+.03*sin(t*.69+j*.37));
      const alpha=(.26+.235*cos(t*1.11+j))*(.94+air*.8);
      mote(p,x,y,.86+.69*sin(j*1.81),alpha);
    }
    p.globalAlpha=1;
  }

  // Allocate only the visible scene. Keep the last frame on screen until
  // the next composition has decoded and painted a complete frame.
  let painting=null,sceneTime=0,jobToken=0,waiting='',failedJob='',lastSize='';
  function sceneFrame(state,dt=0){
    const {unit,p,dpr,w,h}=state;
    p.save();
    try{
      p.setTransform(dpr,0,0,dpr,0,0);
      p.lineCap='round';p.lineJoin='round';
      unit.draw({time:sceneTime,dt,still:!animated,energy:clamp(rms*1.46),
        notes:touches,pointer:point});
    }finally{p.restore()}
  }
  function sizeArt(state,w,h){
    const dpr=Math.min(window.devicePixelRatio||1,1.8,2290/w,1620/h,Math.sqrt(3024000/(w*h)));
    state.c.width=Math.ceil(w*dpr);state.c.height=Math.ceil(h*dpr);
    state.w=w;state.h=h;state.dpr=dpr;
    state.unit.resize(w,h,dpr);
  }
  function releaseArt(old){
    if(!old)return;
    old.unit.destroy?.();old.c.remove();old.c.width=old.c.height=0;
  }
  async function loadPainting(){
    if(!surface||(!expanded&&!bankVisible))return;
    const box=surface.getBoundingClientRect(),w=box.width,h=box.height;
    if(!w||!h)return;
    const key=scene.key,ratio=w/h;
    const tag=key+' '+w+' '+h;
    lastSize=tag;
    if(tag===waiting||tag===failedJob)return;
    const wrap=$(panel,'.ink-wash'),notice=$(panel,'.ink-wait'),retry=$(panel,'[data-retry]');
    const run=++jobToken;
    waiting='';retry.hidden=true;notice.hidden=true;
    if(painting?.key===key&&painting.files===painting.factory.assets(ratio).join('/')){
      if(painting.w!==w||painting.h!==h){
        sizeArt(painting,w,h);sceneFrame(painting);
      }
      wrap.classList.remove('changing');return;
    }
    waiting=tag;
    if(painting)wrap.classList.add('changing');
    setTimeout(()=>{if(waiting===tag&&run===jobToken)notice.hidden=false},490);
    let fresh;
    try{
      const arts=await artwork('art',key,ratio);
      if(run!==jobToken||key!==scene.key)return;
      const c=make('canvas','moving-scroll');
      const p=c.getContext('2d',{alpha:false,desynchronized:false});
      const unit=arts.factory({ctx:p,asset:arts.asset});
      fresh={c,p,unit,key,factory:arts.factory,files:arts.files};
      sizeArt(fresh,w,h);sceneFrame(fresh);
      const old=painting;painting=fresh;
      wrap.classList.remove('changing');wrap.style.removeProperty('background-image');
      // The new picture really moves under the travelling edge of the scroll.
      // Older renderers and still mode go straight to the complete picture.
      if(old&&old.key!==key&&animated&&c.animate&&visibleHere()){
        wrap.append(c);
        const from=panel.dataset.turn==='prev'?'inset(0 100% 0 0)':'inset(0 0 0 100%)';
        const change=c.animate([{clipPath:from,opacity:.46},{clipPath:'inset(0 0 0 0)',opacity:1}],
          {duration:610,easing:'cubic-bezier(.16,.72,.27,1)'});
        change.finished.then(()=>releaseArt(old),()=>releaseArt(old));
      }else{
        wrap.replaceChildren(c);releaseArt(old);
      }
      panel.dataset.ready=key;requestFrame(true);
    }catch(e){
      if(run!==jobToken)return;
      failedJob=tag;releaseArt(fresh);
      releaseArt(painting);painting=null;
      wrap.classList.remove('changing');wrap.style.backgroundImage='url("'+root+'views/'+key+'.webp'+version+'")';
      retry.hidden=false;
    }finally{
      if(run===jobToken){waiting='';notice.hidden=true}
    }
  }
  function draw(now){
    frame=0;
    if(document.hidden||picker?.open||openStudio())return;
    const hero=stageVisible&&!expanded&&head;
    const visible=surface&&(bankVisible||expanded);
    if(!hero&&!visible)return;
    const active=animated&&(audioOn||airOn||now-lastTouch<2450||pointer.force>.02);
    if(!dirty&&now-previous<(active?30:visible?40:74)){requestFrame();return}
    const dt=animated&&previous?clamp((now-previous)/1000,0,.07):0;
    previous=now;dirty=false;
    readSound();
    if(!animated){rms=bass=air=0;spectrum.fill(0);pointer.force=0;ripples.length=0;touches.fill(0)}
    pointer.force*=.931;
    for(let i=0;i<5;i++)touches[i]*=Math.exp(-dt*3.28);
    while(ripples.length&&now-ripples[0].born>2070)ripples.shift();
    if(visible){
      const target=prepare(surface);
      if(target&&scene.key+' '+target.w+' '+target.h!==lastSize)loadPainting();
      if(painting?.key===scene.key){
        sceneTime+=dt;
        sceneFrame(painting,dt);
      }
      if(!blank){
        if(animated&&audioOn&&rms>.33&&rms-lastPeak>.05&&now-lastTouch>540){
          ripples.push({index:spectrum.indexOf(Math.max(...spectrum)),born:now});lastTouch=now;
        }
        lastPeak=rms;
        if(target)river(target,sceneTime,now);
      }
    }
    if(hero){const target=prepare(head);if(target)overture(target,animated?now/1000:0)}
    if(animated&&(visible||active||now<7400))requestFrame();
  }
  document.addEventListener('visibilitychange',()=>{
    if(document.hidden){silence();point.active=false;lab?.blur()}
    else {previous=0;requestFrame(true)}
  });
  window.addEventListener('pageshow',()=>requestFrame(true));
  if (stage) {
    stage.innerHTML='<button type="button" data-play>'+play+'<span data-play-label>聆听配乐</span></button>'+
      '<span class="music-divide" aria-hidden="true"></span><button type="button" data-show>'+bars+'声游七境</button>'+
      '<span class="music-divide" aria-hidden="true"></span>'+button('try',icon('studio')+'试乐器');
    stage.hidden=false;
    playbackButton($(stage,'[data-play]'));
    $(stage,'[data-show]').addEventListener('click',e=>show(e.currentTarget));
    $(stage,'[data-try]').addEventListener('click',e=>{show(e.currentTarget);learn()});
    observeCanvas(head);
    const cover=stage.closest('.stage');
    watch(stage,vis=>{stageVisible=vis;compactPlayer();requestFrame(true);});
    cover.addEventListener('pointermove',e=>{
      if(!animated||e.pointerType==='touch'||expanded)return;
      const r=head.getBoundingClientRect();
      pointer.x=clamp((e.clientX-r.left)/r.width);
      pointer.y=clamp((e.clientY-r.top)/r.height);
      pointer.force=1;requestFrame();
    },{passive:true});
    construct();
    if(location.hash==='#listen'){
      deck.scrollIntoView({block:'start',behavior:'instant'});
      const start=new URL(location.href).searchParams.get('study');
      if(['free','step','quiz','listen'].includes(start)){
        bankVisible=true;loadPainting();learn(start,true);
      }
    }
  } else if (header) {
    launch=make('button','music-open',bars+'<span class="sr-only">听配乐，声游七境</span>');
    launch.type='button';
    launch.title='听配乐，声游七境';
    launch.setAttribute('aria-haspopup','dialog');
    launch.addEventListener('click',()=>show(launch));
    header.prepend(launch);
  }
})();
