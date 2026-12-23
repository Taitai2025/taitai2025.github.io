/* A single, opt-in instrument. The stage, scroll and expanded view share the
   same recording and the same five keys. No audio request on page load. */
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
  const notes = [
    ['宫',1,'D',1],['商',2,'E',1.122462],['角',3,'F♯',1.259921],
    ['徵',5,'A',1.498307],['羽',6,'B',1.681793]
  ];
  const activations = new Set();
  const spectrum = new Float32Array(5);
  const hands = new Map();
  const ripples = [];
  const path = '/scores/sound/';
  const track = new Audio();
  track.preload = 'none';
  let panel, modal, nowPlaying, launch, controls, surface, keys, live, seek, volume, handle, trigger;
  let bankVisible = false, stageVisible = !!stage, expanded = false, initiated = false;
  let context, analyser, master, source, energy, envelope, pending, resonator;
  let audioOn = false, gain = .68, prevGain = gain, lastTouch = 0, noteCount = 0;
  const voices = new Set();
  let calmTimer;
  const clamp = (t,min=0,max=1) => Math.min(max, Math.max(min,t));
  const time = t => Math.floor(t/60)+':'+String(Math.floor(t%60)).padStart(2,'0');
  const report = text => {
    if (!live) return;
    live.textContent = text;
    live.hidden = !text;
    if (live.hidden) return;
    window.clearTimeout(calmTimer);
    calmTimer = window.setTimeout(() => report(''),5800);
  };
  // Create the media graph only from a visitor's own click or keystroke.
  function unlock() {
    const AudioEngine = window.AudioContext || window.webkitAudioContext;
    if (!context && AudioEngine) {
      try {
        context = new AudioEngine();
        analyser = context.createAnalyser();
        analyser.fftSize = 2048;
        analyser.smoothingTimeConstant = .56;
        analyser.minDecibels = -85;
        analyser.maxDecibels = -18;
        energy = new Uint8Array(analyser.frequencyBinCount);
        envelope = new Uint8Array(analyser.fftSize);
        master = context.createGain();
        master.gain.value = gain;
        analyser.connect(master).connect(context.destination);
        source = context.createMediaElementSource(track);
        source.connect(analyser);
      } catch {
        context?.close().catch(() => {});
        analyser = master = source = context = null;
      }
    }
    if (context?.state === 'suspended') context.resume().catch(() => {});
    if (!context) track.volume = gain;
  }
  // A dry single attack from the opening D, transposed like a sampler.
  function sample() {
    if (resonator) return Promise.resolve(resonator);
    if (!pending) {
      pending = fetch(path+'pluck.mp3',{cache:'force-cache'}).then(r => {
        if (!r.ok) throw Error('Audio unavailable');
        return r.arrayBuffer();
      }).catch(() => { pending = null; return null; });
    }
    return pending;
  }
  function ring(index) {
    const key = keys[index];
    const born = performance.now();
    const token = String(++noteCount);
    key.dataset.strike = token;
    window.setTimeout(() => { if (key.dataset.strike === token) delete key.dataset.strike; },620);
    ripples.push({index,born});
    if (ripples.length>14) ripples.shift();
    lastTouch = born;
    requestFrame(true);
  }
  async function strike(index) {
    if (index < 0 || index >= notes.length) return;
    unlock();
    ring(index);
    if (gain===0) { report('声音已关闭，点击音量图标可以开启。'); return; }
    const rate = notes[index][3];
    if (!context) {
      const audio = new Audio(path+'pluck.mp3');
      audio.preservesPitch = false;
      audio.playbackRate = rate;
      audio.volume = gain;
      audio.play().catch(() => report('暂时无法播放弦音，请检查网络后再试。'));
      return;
    }
    const start = performance.now();
    if (!resonator) {
      const data = await sample();
      if (!data) { report('弦音未加载，请检查网络后再拨一次。'); return; }
      try {
        resonator ||= data instanceof ArrayBuffer ?
          await context.decodeAudioData(data.slice(0)) : data;
      } catch {
        pending = null;
        report('当前浏览器无法解码弦音。');
        return;
      }
    }
    if (performance.now()-start>2600 || document.hidden || (!expanded && !bankVisible)) return;
    const note = context.createBufferSource();
    const level = context.createGain();
    const now = context.currentTime;
    note.buffer = resonator;
    note.playbackRate.value = rate;
    level.gain.value = audioOn ? .56 : .8;
    note.connect(level).connect(analyser);
    const voice = {note,level};
    if (voices.size>=7) {
      const old = voices.values().next().value;
      old.level.gain.setTargetAtTime(0,now,.013);
      old.note.stop(now+.067);
      voices.delete(old);
    }
    voices.add(voice);
    note.onended = () => { voices.delete(voice); note.disconnect(); level.disconnect(); };
    note.start();
    if (performance.now()-start>170) ring(index);
  }
  function setGain(value) {
    gain = clamp(value);
    if (gain>0) prevGain=gain;
    if (master) master.gain.setTargetAtTime(gain,context.currentTime,.018);
    else track.volume = gain;
    if (volume) {
      volume.value = Math.round(gain*100);
      volume.style.setProperty('--progress',volume.value+'%');
      const mute = $(controls,'[data-mute]');
      mute.setAttribute('aria-label',gain?'静音':'取消静音');
      mute.setAttribute('aria-pressed',String(!gain));
      mute.title = gain?'静音':'取消静音';
    }
  }
  function ensureTrack() {
    if (!track.hasAttribute('src') || track.error) track.src=path+'spring.mp3';
  }
  function progress() {
    if (!seek) return;
    const t = track.currentTime||0;
    const end = track.duration || 68;
    seek.max = end;
    seek.value = t;
    seek.style.setProperty('--progress',clamp(t/end)*100+'%');
    seek.setAttribute('aria-valuetext',time(t)+' / '+time(end));
    $(controls,'[data-time]').textContent = time(t);
  }
  function compactPlayer() {
    if (nowPlaying) nowPlaying.hidden=!initiated || expanded || bankVisible || stageVisible || track.ended;
  }
  function updatePlay() {
    audioOn = !track.paused && !track.ended;
    activations.forEach(button => {
      const label = audioOn?'暂停配乐':track.ended?'重新聆听':track.currentTime>0?'继续聆听':'聆听配乐';
      button.setAttribute('aria-label',label+'《弦上春山》');
      button.title = label+'《弦上春山》';
      button.classList.toggle('is-sounding',audioOn);
      const name = $(button,'[data-play-label]');
      if (name) name.textContent = label;
    });
    [panel,nowPlaying,launch,stage].forEach(node => node?.classList.toggle('music-on',audioOn));
    progress();
    compactPlayer();
    requestFrame(true);
  }
  function togglePlay() {
    if (!track.paused && !track.ended) { track.pause(); return; }
    if (!panel) construct();
    initiated = true;
    unlock();
    ensureTrack();
    if (!gain) setGain(prevGain);
    if (track.ended) track.currentTime=0;
    report('');
    track.play().catch(err => {
      if (err.name==='AbortError') return;
      updatePlay();
      if (stage && !expanded && stageVisible) show(stage.querySelector('[data-play]'));
      report('配乐暂时无法播放，请检查网络并重试。');
    });
  }
  ['play','pause','ended','playing','error'].forEach(evt=>track.addEventListener(evt,updatePlay));
  ['timeupdate','durationchange','loadedmetadata','seeked'].forEach(evt=>track.addEventListener(evt,progress));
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
  function visuals() {
    if (panel) {
      const toggle=$(panel,'[data-motion]');
      toggle.textContent = animated?'静止画面':'开启动效';
      toggle.setAttribute('aria-pressed',String(!animated));
    }
    [panel,stage,launch,nowPlaying].forEach(n=>n?.classList.toggle('still',!animated));
    requestFrame(true);
  }
  motion?.addEventListener?.('change',()=>{animated=!motion.matches; visuals();});
  function keysOn() {
    const bar = $(panel,'.ink-keyboard');
    const indexAt = e => {
      const r=bar.getBoundingClientRect();
      if (e.clientY<r.top-10 || e.clientY>r.bottom+10 || e.clientX<r.left || e.clientX>r.right) return -1;
      return clamp(Math.floor(5*(e.clientX-r.left)/r.width),0,4);
    };
    bar.addEventListener('pointerdown',e => {
      if (e.button!==0) return;
      const index=indexAt(e);
      if (index<0) return;
      hands.set(e.pointerId,index);
      if (e.pointerType==='mouse') keys[index].focus({preventScroll:true});
      bar.setPointerCapture?.(e.pointerId);
      strike(index);
    });
    bar.addEventListener('pointermove',e => {
      if (!hands.has(e.pointerId)) return;
      const index=indexAt(e);
      const last=hands.get(e.pointerId);
      if (index===last) return;
      hands.set(e.pointerId,index);
      if (index>=0) strike(index);
    });
    for(const evt of ['pointerup','lostpointercapture','pointercancel']) bar.addEventListener(evt,e=>hands.delete(e.pointerId));
    keys.forEach((button,index)=>{
      button.addEventListener('click',e=>{ if(!e.detail || !window.PointerEvent) strike(index); });
      button.addEventListener('focus',sample);
    });
    panel.addEventListener('keydown',e=>{
      if (e.altKey||e.ctrlKey||e.metaKey||e.isComposing||e.repeat||e.target.matches('input'))return;
      const index = notes.findIndex(note=>String(note[1])===e.key);
      if (index<0) return;
      e.preventDefault();strike(index);
    });
    bar.addEventListener('pointerenter',()=>{if(!resonator) sample();},{once:true});
  }
  function construct() {
    if (panel) return;
    const keyHTML = notes.map(([name,num,pitch])=>
      '<button type="button" aria-label="'+name+num+'，拨奏'+name+'音，'+pitch+'" aria-keyshortcuts="'+num+'">'+
      '<span>'+name+'</span><small>'+num+'</small></button>').join('');
    const volumeIcon = svg('<path d="m4 9 4 0 5-4v14l-5-4H4z"/><path class="on" d="M16 9q3 3 0 6m3-9q5 6 0 12"/><path class="off" d="m17 10 4 4m0-4-4 4"/>');
    panel=make('section','ink-concert',
      '<div class="ink-sheet"><div class="ink-wash"></div><canvas class="ink-water" aria-hidden="true"></canvas>'+
      '<div class="ink-composition"><div class="ink-title"><h2 id="spring-hill">弦上春山</h2>'+
      '<p><span>轻点或滑拨五弦</span><span class="with-keys">，也可用数字键 1、2、3、5、6</span></p></div>'+
      '<div class="ink-corner"><button type="button" data-motion>静止画面</button>'+
      '<button type="button" data-zoom aria-label="展开画卷" title="展开画卷">'+expand+'</button></div>'+
      '<div class="ink-keyboard" role="group" aria-label="D 宫五声音阶，可滑动或用数字键 1、2、3、5、6 演奏">'+keyHTML+'</div>'+
      '<p role="status" class="music-message" hidden></p>'+
      '<div class="ink-controls"><button type="button" data-play>'+play+'</button>'+
      '<div class="ink-credit"><span>网站配乐</span><small>Sound 生成</small></div>'+
      '<time data-time>0:00</time><input type="range" data-seek aria-label="配乐播放进度" min="0" max="68" step=".1" value="0"><time>1:08</time>'+
      '<button type="button" data-mute aria-label="静音">'+volumeIcon+'</button>'+
      '<input type="range" data-volume aria-label="音量" min="0" max="100" value="68"></div></div></div>');
    panel.setAttribute('aria-labelledby','spring-hill');
    surface=$(panel,'.ink-water');
    controls=$(panel,'.ink-controls');
    handle=$(panel,'[data-zoom]');
    seek=$(controls,'[data-seek]');
    volume=$(controls,'[data-volume]');
    live=$(panel,'.music-message');
    keys=[...panel.querySelectorAll('.ink-keyboard button')];
    playbackButton($(controls,'[data-play]'));
    $(controls,'[data-mute]').addEventListener('click',()=>setGain(gain>0?0:prevGain));
    volume.addEventListener('input',()=>setGain(volume.valueAsNumber/100));
    seek.addEventListener('input',()=>{
      ensureTrack();
      const t=seek.valueAsNumber;
      if (!track.readyState) track.preload='metadata';
      track.currentTime = t;
      progress(); requestFrame(true);
    });
    handle.addEventListener('click',()=>expanded?modal.close():show(handle));
    $(panel,'[data-motion]').addEventListener('click',()=>{animated=!animated;visuals();});
    keysOn();
    modal=make('dialog','ink-modal');
    modal.setAttribute('aria-label','弦上春山 · 五音互动');
    modal.addEventListener('close',()=>{
      expanded=false;
      hands.clear();
      document.documentElement.classList.remove('scroll-open');
      panel.classList.remove('is-expanded');
      handle.innerHTML=expand;
      handle.setAttribute('aria-label','展开画卷');
      handle.title='展开画卷';
      if (deck) deck.append(panel);
      else panel.remove();
      updatePlay();
      if(trigger?.isConnected&&!trigger.hidden) trigger.focus({preventScroll:true});
      else launch?.focus({preventScroll:true});
    });
    document.body.append(modal);
    nowPlaying=make('div','music-strip',
      '<button type="button" data-play>'+play+'</button><button type="button" data-show aria-label="打开五音互动">'+bars+'弦上春山</button>'+
      '<button type="button" data-stop aria-label="停止配乐并关闭播放器">'+close+'</button>');
    nowPlaying.hidden=true;
    document.body.append(nowPlaying);
    playbackButton($(nowPlaying,'[data-play]'));
    $(nowPlaying,'[data-show]').addEventListener('click',e=>show(e.currentTarget));
    $(nowPlaying,'[data-stop]').addEventListener('click',()=>{
      initiated=false;track.pause();track.currentTime=0;updatePlay();
    });
    if (deck) {
      deck.append(panel);
      watch(deck,vis=>{bankVisible=vis; compactPlayer(); requestFrame(true);});
    }
    observeCanvas(surface);
    setGain(gain);visuals();updatePlay();
  }
  function show(opener) {
    construct();
    if (typeof modal.showModal!=='function') {
      (deck || document.body).append(panel);
      panel.scrollIntoView({block:'center'});
      return;
    }
    trigger=opener;
    expanded=true;
    panel.classList.add('is-expanded');
    modal.append(panel);
    handle.innerHTML=close;
    handle.title='收起画卷';
    handle.setAttribute('aria-label','收起画卷');
    document.documentElement.classList.add('scroll-open');
    modal.showModal();
    handle.focus({preventScroll:true});
    sample();
    compactPlayer();
    requestFrame(true);
  }

  // The painted scene is fixed. Ripples and silk threads are plotted live.
  // Nothing runs behind a hidden tab or outside the visible part of the page.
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
      const scale = Math.min(window.devicePixelRatio||1,2,2400/w,1630/h);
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
    const listening=analyser&&(audioOn||voices.size>0)&&gain>0;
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
    for(let i=0;i<notes.length;i++){
      const hz=294*notes[i][3];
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
    const depth=Math.min(h*.128,90);
    const glow=p.createLinearGradient(0,0,w,0);
    glow.addColorStop(0,'#ffcf7030');glow.addColorStop(.25,'#fce8a4');
    glow.addColorStop(.5,'#fff9d7');glow.addColorStop(.75,'#ffd984');glow.addColorStop(1,'#ffcf7030');
    const steps=quiet?134:252,samples=[];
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
    const layers=w>640?28:16;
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
    for(let j=0;j<(quiet?34:86);j++){
      const x=w*(.5+.48*cos(j*72.063)+.019*cos(t*.24+j*.1));
      const y=h*(.49+.297*cos(j*19.72)+.03*sin(t*.69+j*.37));
      const alpha=(.26+.235*cos(t*1.11+j))*(.94+air*.8);
      mote(p,x,y,.86+.69*sin(j*1.81),alpha);
    }
    p.globalAlpha=1;
  }
  function draw(now) {
    frame=0;
    if (document.hidden) return;
    const hero=stageVisible&&!expanded&&head;
    const visible=surface&&(bankVisible||expanded);
    if (!hero&&!visible) return;
    const active=animated&&(audioOn||now-lastTouch<2600||pointer.force>.02);
    if (!dirty && now-previous < (active?31:71)) {requestFrame();return;}
    previous=now;
    dirty=false;
    readSound();
    const t=animated?now/1000:0;
    if (!animated) {rms=bass=air=0; spectrum.fill(0); pointer.force=0; ripples.length=0;}
    pointer.force*=.931;
    while (ripples.length && now-ripples[0].born>2070) ripples.shift();
    if(visible){
      if(animated && audioOn && rms>.37 && rms-lastPeak>.064 && now-lastTouch>530) {
        ripples.push({index:spectrum.indexOf(Math.max(...spectrum)),born:now});
        lastTouch=now;
      }
      lastPeak=rms;
      const target=prepare(surface);if(target) river(target,t,now);
    }
    if(hero){const target=prepare(head);if(target)overture(target,t);}
    if(animated&&(visible||active||now<7400))requestFrame();
  }
  document.addEventListener('visibilitychange',()=>requestFrame(true));
  window.addEventListener('pageshow',()=>requestFrame(true));
  if (stage) {
    stage.innerHTML='<button type="button" data-play>'+play+'<span data-play-label>聆听配乐</span></button>'+
      '<span class="music-divide" aria-hidden="true"></span><button type="button" data-show>'+bars+'拨弦入画</button>';
    stage.hidden=false;
    playbackButton($(stage,'[data-play]'));
    $(stage,'[data-show]').addEventListener('click',e=>show(e.currentTarget));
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
    if(location.hash==='#listen')deck.scrollIntoView({block:'center'});
  } else if (header) {
    launch=make('button','music-open',bars+'<span class="sr-only">听配乐，拨弦入画</span>');
    launch.type='button';
    launch.title='听配乐，拨弦入画';
    launch.setAttribute('aria-haspopup','dialog');
    launch.addEventListener('click',()=>show(launch));
    header.prepend(launch);
  }
})();
