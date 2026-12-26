/* 声游七境 · 小乐坊. Independent of the catalogue. Audio, key handling
   and painting playback are shared with the scroll. No microphone or upload. */
(() => {
  'use strict';
  // Digits below are indices into five playable spots, not pitches from
  // the linked works. Exercises cover scales, intervals, attacks and release.
  const lessons={
    spring:{
      sub:'D 调 · 五根筝弦',term:'筝码与琴弦',
      tip:'在筝码右侧上下滑过五根亮弦，向下音渐高。绿弦是 5。',
      marks:['十一弦','十弦','九弦','八弦','七弦'],tone:['D4','E4','F♯4','A4','B4'],
      caption:'看一看弦下的小木桥。每根弦都有自己的筝码，筝码右侧用来弹奏，左侧可以按弦改变音高。先单独拨一下绿弦，再把手指从上往下掠过，听五个音怎样叠在一起。',
      listen:'先听《渔舟唱晚》里的慢板，留意一个音弹出以后，余音还会怎样变化。再换《寒鸦戏水》，听左手怎样让琴声有了起伏。',
      link:'古筝',pairs:[
        ['BV1cW41187eH','渔舟唱晚','王中山 · 古筝独奏'],
        ['BV1gK4y1Q7kd','寒鸦戏水','许菱子 · 古筝独奏']
      ],
      steps:[
        ['认五弦','01234','从十一弦弹到七弦，留意绿色的那一根。'],
        ['往返刮奏','43210123','从高音往回拨，再由低到高滑一遍。']
      ]
    },
    rain:{
      sub:'D 调 · 内外两弦',term:'两根弦，一把弓',
      tip:'上排是内弦，下排是外弦。从空弦起向右滑，按住拉长弓。',
      marks:['内弦空弦','内弦一指','内弦二指','外弦空弦','外弦一指'],tone:['D4','E4','F♯4','A4','B4'],
      caption:'二胡的弓毛穿在两弦之间。左手按弦决定音高，右手运弓让声音延续。这里把两根弦平展开，方便看指位。先拉响内外两根空弦，再在同一排慢慢移动，听音与音怎样连在一起。',
      listen:'把《江南春色》开头的长音听成一句话，找一找它在哪里换气。再看选段讲解，留意手指与弓怎样配合。',
      link:'二胡',pairs:[
        ['BV1P4UoYaEMX','江南春色','朱婧、李渊清 · 演奏'],
        ['BV1Vt411A74i','江南春色','二胡选段 · 技巧讲解']
      ],
      steps:[
        ['内外换弦','0303','内弦空弦和外弦空弦交替，试着把每一弓拉长。'],
        ['一弓连音','01210343','在内弦上滑出三个音，回到空弦再换到外弦。']
      ]
    },
    dragon:{
      sub:'大鼓 · 木梆 · 小锣',term:'一槌落在何处',
      tip:'鼓心打重拍，往外轻击鼓面和鼓边。左侧木梆连响两下，右侧是锣。',
      marks:['重击','轻击','击边','双击','单击'],tone:['大鼓','大鼓','大鼓','木梆','小锣'],
      caption:'同一面鼓，落槌的地方不同，音色也会变。试着先敲鼓心，再向鼓边移动。这里把力度也分给了不同区域，点一下木梆会自动敲两下。下方数字只代表快捷键。',
      listen:'同一首《龙腾虎跃》，两种现场。跟着一位鼓手听强弱变化，再把注意力放到整支乐队上，找一找齐奏从哪个鼓点进来。',
      link:'打击乐',pairs:[
        ['BV1DY41157n4','龙腾虎跃','中央民族乐团 · 民族管弦乐'],
        ['BV1w4411S7qn','龙腾虎跃','阎学敏与澳门中乐团']
      ],
      steps:[
        ['分清轻重','0101','把鼓心当作重拍，鼓面轻轻回应。'],
        ['锣鼓相答','01230124','两组各四拍，前一组收在木梆，后一组收在小锣。']
      ]
    },
    harvest:{
      sub:'筒音作低音 5 · 降八度体验',term:'一口气，六个孔',
      tip:'沿笛身的五个光点选音，观察六孔开闭。按住续吹，松手换气。',
      marks:['●●●○○○','●●○○○○','●○○○○○','○●●●●●','●●●●●○'],
      speech:['闭六、五、四孔','闭六、五孔','只闭第六孔','开第六孔，其余闭','开第一孔，其余闭'],
      tone:['D4','E4','F♯4','A4','B4'],
      caption:'从靠近吹孔的一端往右，孔序为六、五、四、三、二、一。实心表示按住，空心表示抬指。图上的五个光点用来选音，真正的指法看六个音孔。5 和 6 还需配合超吹。为便于听清变化，这里的声音比常见 D 调曲笛示例低一个八度。',
      listen:'先听《扬鞭催马运粮忙》里短促、跳动的笛声，再听《牧民新歌》里舒展的长线条。想一想，什么时候像在说话，什么时候像在歌唱？',
      link:'竹笛',pairs:[
        ['BV12v411e7xc','扬鞭催马运粮忙','杜如松 · 竹笛独奏'],
        ['BV1yq4y1V7bz','牧民新歌','马宏亮 · 笛子独奏']
      ],
      steps:[
        ['逐孔抬指','01210','观察 1 到 3 的变化，每次只多抬起一根手指。'],
        ['长短气息','00334433','每两个同音为一组，前一个短，后一个拖长。']
      ]
    },
    dunes:{
      sub:'第三弦 · 五个品位',term:'拨片的一来一回',
      tip:'沿第三弦从左往右滑。按住一点，让拨片来回弹挑。',
      marks:['空弦','二品','四品','七品','九品'],tone:['D3','E3','F♯3','A3','B3'],
      caption:'中阮有圆形共鸣箱，指板上排着一道道品。这里用第三弦来听五个音。先听空弦，再移到七品，按弦后振动的弦段变短，声音也随之升高。',
      listen:'《云南回忆》里，试着从乐队衬托中认出中阮圆润的起音。再听《丝绸之路》，找出弹拨乐器和吹管乐器相互应答的地方。',
      link:'中阮',pairs:[
        ['BV11W411X7ub','云南回忆','张鑫华 · 第一乐章'],
        ['BV1Bh4y1C7pr','丝绸之路','中央民族乐团 · 民族管弦乐']
      ],
      steps:[
        ['按品听高低','01230','从空弦向右数到七品，最后再听一次空弦。'],
        ['同音弹挑','00223344','同一个点轻弹两次，再往高处走。']
      ]
    },
    snow:{
      sub:'正调 · 三弦至七弦',term:'散音与泛音',
      tip:'沿光点从左往右试三至七弦。点一下听散音，按住等七徽泛音。',
      marks:['三弦','四弦','五弦','六弦','七弦'],tone:['F2','G2','A2','C3','D3'],
      caption:'古琴有七根弦。右手弹空弦，听到的就是散音。要取泛音，左指轻触徽位，右手弹弦后左指随即离开。七徽在弦的中点，泛音比散音高一个八度。这里按住一音，会先后听到两种音色。',
      listen:'两位琴家，同一首《流水》。先听戴晓莲怎样安排句子之间的停顿，再听李祥霆的演奏，留意水声从一滴一滴到连成一片的变化。',
      link:'古琴',pairs:[
        ['BV1ut411j7Je','流水','戴晓莲 · 古琴示范'],
        ['BV1JE411i7JA','流水','李祥霆 · 唐琴「九霄环佩」']
      ],
      steps:[
        ['空弦听余韵','0420','在三弦和七弦之间听一次高低对照。'],
        ['散泛相对','001122','每根弦先轻点，再按住半秒，听泛音浮起来。']
      ]
    },
    lantern:{
      sub:'子弦 · 五个音位',term:'单弹与轮指',
      tip:'沿子弦由左向右试音，点一下单弹，按住听连绵的轮指。',
      marks:['五相','一品','三品','六品','八品'],tone:['D4','E4','F♯4','A4','B4'],
      caption:'琵琶的四根弦从琴头伸到面板下方。子弦是最细的一根，这里取五个音位。轮指时，右手手指依次拨弦，许多短音连成一条线。试试一个音从轻点变成长按。',
      listen:'先在《阳春白雪》里辨出颗粒分明的弹挑，再听《彝族舞曲》，留意琵琶怎样在乐队上方唱出绵长的旋律。',
      link:'琵琶',pairs:[
        ['BV1Ws41157gK','阳春白雪','吴蛮 · 琵琶独奏'],
        ['BV1wz421o7LU','彝族舞曲','俞嘉与新加坡华乐团']
      ],
      steps:[
        ['找相与品','01210','从五相起步，经过一品、三品，再回到五相。'],
        ['一弹一轮','113344','每个音先单弹一次，再按住，让短音连起来。']
      ]
    }
  };

  window.GuoyueAtelier=api=>{
    const {root,version,chapters,artwork,icon,svg,button,make,play,volumeIcon,$,clamp,
      touchSurface,hitStrip,keyHTML,assignKeys,labels,pitches,perform,stopSequence,silence,setGain}=api;
    const mark='guoyue-scroll.v1.';
    const memory=new Map();
    function local(name,initial){
      if(memory.has(name))return memory.get(name);
      try{return JSON.parse(localStorage.getItem(mark+name))??initial}catch{return initial}
    }
    function remember(name,item){
      memory.set(name,item);
      try{localStorage.setItem(mark+name,JSON.stringify(item));return true}catch{return false}
    }
    const stored=local('drills',{});
    const done=stored&&typeof stored==='object'?stored:{};
    let scene,lesson,keys,active=-1,held=null,mode='free',exercise=0,step=0,pair=false;
    let guide=-1,slow=false,playing='',target=[],answers=[],quiz=0,solved=false;
    let record=[],recording=false,started=0,recordTimer=0,confirmAgain=0,afterClose=null;
    const rows=new Map(),notes=new Float32Array(5);
    let view,t=0,serial=0,animation=true,raf=0,then=0,until=0;
    const modes=[['free','试奏'],['step','跟练'],['quiz','听辨'],['listen','赏听']];
    const open=make('dialog','music-study',
      '<div class="study-page"><header class="study-head">'+
      button('exit',icon('back')+'<span>回到画卷</span>')+
      '<label class="study-route"><span class="sr-only">切换乐器和画卷</span><select aria-label="切换乐器和画卷">'+
      chapters.map((s,i)=>'<option value="'+i+'">'+s.name+' · '+s.instrument+'</option>').join('')+
      '</select>'+icon('next')+'</label><div class="study-sound">'+
      '<input type="range" aria-label="演奏音量" min="0" max="100">'+button('mute',volumeIcon,'静音')+
      '</div></header>'+
      '<div class="study-main"><div class="study-title"><div class="study-legend">'+
      '<h2 id="study-name"></h2><span data-sub></span></div>'+
      '<div class="study-tabs" role="tablist" aria-label="乐器体验">'+
      modes.map(([id,name])=>'<button type="button" data-mode="'+id+'" id="study-'+id+'" role="tab" aria-controls="study-body">'+name+'</button>').join('')+
      '</div></div><div id="study-body" role="tabpanel">'+
      '<div class="study-play"><p class="study-hint"></p>'+
      '<div class="study-easel"><canvas aria-hidden="true"></canvas><span data-busy role="status">正在取琴…</span>'+
      button('reload','重试载入乐器')+'</div>'+
      '<div class="study-notes"><div class="study-keys" role="group">'+keyHTML()+'</div>'+
      '<div class="study-marks" aria-hidden="true"></div></div>'+
      '<div class="study-instructions">'+
      '<div class="study-free"><div class="record-line">'+
      button('record','<i></i><span>录一段</span>')+button('play-take',play+'<span>回放</span>')+
      button('play-scroll',icon('gallery')+'随画回听')+button('erase','清除')+'</div>'+
      '<p class="take-info"></p></div>'+
      '<div class="study-steps"><div class="drill-name">'+button('swap','')+'<span></span></div>'+
      '<div class="drill-row"><ol class="drill-keys"></ol><div class="drill-actions">'+
      button('demo',play+'<span>听示范</span>')+button('tempo','常速')+button('restart','重来')+
      '</div></div></div>'+
      '<div class="study-quiz"><div class="quiz-line">'+button('pair','单音')+
      '<div class="quiz-answer"></div>'+button('quiz-play',play+'<span>听一听</span>')+
      button('question','下一题')+'</div></div>'+
      '<p class="study-state" role="status" aria-live="polite"></p></div></div>'+
      '<div class="study-read" hidden></div></div></div></div>');
    open.setAttribute('aria-labelledby','study-name');
    document.body.append(open);
    const get=sel=>$(open,sel),at=tag=>get('[data-'+tag+']'),bind=(tag,fn)=>at(tag).addEventListener('click',fn);
    const canvas=get('canvas'),ctx=canvas.getContext('2d'),box=get('.study-easel'),keybar=get('.study-keys');
    const say=text=>get('.study-state').textContent=text;
    at('reload').hidden=true;
    function unlockAndLoad(){
      api.wake().catch(()=>{if(open.open)say('音色暂时未载入，可再试一次。')});
    }
    function volume(value){
      const mute=at('mute');
      mute.title=value?'静音':'取消静音';
      mute.setAttribute('aria-label',mute.title);
      mute.setAttribute('aria-pressed',String(value===0));
      get('[type=range]').value=Math.round(100*value);
    }
    get('[type=range]').addEventListener('input',e=>setGain(e.target.valueAsNumber/100));
    bind('mute',()=>setGain(api.volume()?0:.68));
    function resize(){
      if(!open.open||!view||mode==='listen')return;
      const {width:w,height:h}=box.getBoundingClientRect();
      if(!w||!h)return;
      const d=Math.min(devicePixelRatio||1,2.5,2820/w,1170/h);
      if(view.w===w&&view.h===h&&view.d===d)return;
      view.d=d;view.w=w;view.h=h;
      canvas.width=Math.round(w*d);canvas.height=Math.round(h*d);
      view.unit.resize(w,h,d);
      redraw();
    }
    if('ResizeObserver' in window)new ResizeObserver(resize).observe(box);
    else window.addEventListener('resize',resize);
    function dispose(){
      view?.unit.destroy?.();view=null;
      canvas.width=canvas.height=0;
      cancelAnimationFrame(raf);raf=0;
    }
    async function mount(){
      const id=++serial;
      dispose();then=t=0;
      at('busy').textContent='正在载入'+scene.instrument+'…';
      at('busy').hidden=false;at('reload').hidden=true;
      try{
        const art=await artwork('studio',scene.key,box.clientWidth/(box.clientHeight||1));
        if(serial!==id||!open.open)return;
        view={unit:art.factory({ctx,asset:art.asset})};
        at('busy').hidden=true;resize();
      }catch{
        if(id!==serial||!open.open)return;
        at('busy').hidden=true;at('reload').hidden=false;
        say('图示暂时没有载入，仍可以用下方的五个按键演奏。');
      }
    }
    bind('reload',mount);
    function redraw(duration=950){
      until=Math.max(until,performance.now()+duration);
      if(!raf&&view&&open.open&&!document.hidden&&mode!=='listen')raf=requestAnimationFrame(frame);
    }
    function frame(now){
      raf=0;
      if(!open.open||!view?.w||mode==='listen'||document.hidden)return;
      if(then&&now-then<21&&animation){raf=requestAnimationFrame(frame);return}
      const dt=then?clamp((now-then)/1000,0,.065):0;
      then=now;
      if(animation)t+=dt;
      const d=view.d;
      for(let i=0;i<5;i++)notes[i]*=Math.exp(-dt*4.3);
      if(held)notes[held.index]=Math.max(.48,notes[held.index]);
      ctx.save();ctx.setTransform(d,0,0,d,0,0);
      ctx.clearRect(0,0,view.w,view.h);
      view.unit.draw({time:t,dt:animation?dt:0,still:!animation,notes,active,guide,
        held:!!held,position:held?.location||null});
      ctx.restore();
      if(animation&&(now<until||held||guide>=0))raf=requestAnimationFrame(frame);
    }
    function light(index){
      guide=index;
      keys?.forEach((button,i)=>{
        button.classList.toggle('guided',index===i);
        if(index===i)button.setAttribute('aria-current','step');
        else button.removeAttribute('aria-current');
      });
      redraw();
    }
    function flash(index,power){
      if(!open.open)return;
      notes[index]=power;
      const mark=String(performance.now());
      keys[index].dataset.strike=mark;
      setTimeout(()=>{
        if(keys[index].dataset.strike===mark){
          delete keys[index].dataset.strike;
          if(!animation){notes[index]=0;redraw()}
        }
      },350);
      redraw(1300);
    }
    const noteName=index=>labels(scene.key)[index];
    const shortName=i=>scene.key==='dragon'?noteName(i):String(pitches[i]);
    const place=i=>(lesson.speech||lesson.marks)[i];
    function describe(i){
      const first=noteName(i)+' '+pitches[i];
      return first+'　'+place(i)+' · '+lesson.tone[i]+(scene.key==='harvest'&&i>=3?' · 超吹':'');
    }
    function strike(hit){
      active=hit.index;held=hit;
      keys.forEach((b,i)=>b.classList.toggle('is-held',i===active));
      if(!hit.demo){
        if(mode==='free'&&recording)capture(hit);
        if(mode==='step')advance(active);
        if(mode==='quiz')guess(active);
      }
      if(mode==='free')say(describe(active));
      redraw();
    }
    function release(hit){
      if(hit===held){held=null;keys[hit.index]?.classList.remove('is-held');redraw(1500)}
      const row=rows.get(hit);
      if(row){row.length=clamp(Math.round(performance.now()-hit.stamp),44,60000-row.at);rows.delete(hit)}
    }
    touchSurface(keybar,hitStrip,{keyboard:true});
    touchSurface(canvas,(x,y)=>view?.unit.hit(x,y)??-1);

    function isSaved(key=scene.key){return local('take.'+key,null)}
    const clock=ms=>Math.floor(ms/60000)+':'+String(Math.floor(ms/1000)%60).padStart(2,'0');
    const duration=events=>events.reduce((n,ev)=>Math.max(n,ev.at+ev.length),0);
    function playbackUI(kind){
      playing=kind;
      for(const [id,text]of [['demo','听示范'],['play-take','回放'],['quiz-play',target.length?'再听一遍':'听一听']]){
        const b=at(id),on=kind===id;
        b.classList.toggle('is-sounding',on);b.setAttribute('aria-pressed',String(on));
        $(b,'span').textContent=on?'停止':text;
      }
    }
    async function listen(kind,events,options={}){
      if(playing===kind){silence();return}
      silence();playbackUI(kind);
      const ok=await perform(events,{...options,onEnd:complete=>{
        playbackUI('');options.onEnd?.(complete);
      }});
      if(ok===false&&open.open)say('这次未能播放，请检查网络后重试。');
    }
    function recordingState(){
      const have=record.length>0;
      const elapsed=recording?(started?performance.now()-started:0):duration(record);
      const recordLabel=recording?'停止 '+clock(elapsed):have?'另录一段':'录一段';
      at('record').classList.toggle('recording',recording);
      $(at('record'),'span').textContent=recordLabel;
      at('record').setAttribute('aria-pressed',String(recording));
      for(const key of ['play-take','play-scroll','erase'])at(key).hidden=recording||!have;
      get('.take-info').textContent=recording?(started?'最多 60 秒或 320 次落指':'弹第一个音开始计时'):(have?
        clock(elapsed)+' · '+record.length+' 次落指 · 仅存这台设备':
        '数字键 1、2、3、5、6 也能演奏 · 无需麦克风');
    }
    function capture(hit){
      if(!started){
        started=hit.stamp;record=[];
      }
      const atMs=Math.round(hit.stamp-started);
      if(atMs>=59950||record.length>=320){finishRecording();return}
      const event={index:hit.index,at:atMs,length:80,velocity:hit.velocity,from:hit.from};
      record.push(event);rows.set(hit,event);
      recordingState();
    }
    function finishRecording(){
      if(!recording)return;
      clearInterval(recordTimer);
      rows.forEach((_,hit)=>release(hit));
      recording=false;
      if(record.length&&started){
        const ok=remember('take.'+scene.key,record);
        say(ok?'已录好。可以随画回听，也可以继续试奏。':'浏览器限制了存储，这次录音只在本次页面里保留。');
      }else say(lesson.tip);
      if(!started)record=isSaved()||[];
      started=0;recordingState();
    }
    function secondPress(key,msg){
      const b=at(key);
      if(b.dataset.confirm){clearTimeout(confirmAgain);delete b.dataset.confirm;return true}
      if(confirmAgain)clearTimeout(confirmAgain);
      for(const c of open.querySelectorAll('[data-confirm]'))delete c.dataset.confirm;
      b.dataset.confirm='true';say(msg);
      confirmAgain=setTimeout(()=>{
        if(b.dataset.confirm){delete b.dataset.confirm;if(mode==='free')say(scene.trick)}
      },3800);
      return false;
    }
    bind('record',()=>{
      if(recording){finishRecording();return}
      if(record.length&&!secondPress('record','再点一次「另录一段」，新演奏会替换上一段。'))return;
      silence();unlockAndLoad();started=0;recording=true;
      recordTimer=setInterval(()=>{
        if(started&&performance.now()-started>=60000)finishRecording();
        else recordingState();
      },300);
      recordingState();say('准备好了，弹出第一个音吧。');
    });
    bind('erase',()=>{
      if(!secondPress('erase','再点一次「清除」将删除这件乐器上录的演奏。'))return;
      silence();record=[];remember('take.'+scene.key,null);
      recordingState();say('这一段已清除。');at('record').focus();
    });
    bind('play-take',()=>listen('play-take',record,{onEnd:ok=>{if(ok)say('回放完毕。试试「随画回听」，让画卷跟着你演奏。')}}));
    bind('play-scroll',()=>{
      const events=record.slice();unlockAndLoad();
      afterClose=()=>api.replayInView(events);
      open.close();
    });
    const drill=()=>lesson.steps[exercise];
    const drills=()=>drill()[1].split('').map(Number);
    const finished=()=>step>=drill()[1].length;
    function progress(){
      const seq=drills(),line=get('.drill-keys');
      Array.from(line.children).forEach((li,i)=>{
        li.classList.toggle('passed',i<step);
        li.classList.toggle('needed',i===step);
        if(i===step)li.setAttribute('aria-current','step');
        else li.removeAttribute('aria-current');
      });
      light(finished()?-1:seq[step]);
      const swap=at('swap');
      swap.textContent=finished()?'下一练 →':(exercise?'第二练':'第一练')+' · '+drill()[0]+' ⇄';
      swap.title='切换练习';
    }
    function drillInit(){
      stopSequence();step=0;
      const sequence=drills();
      get('.drill-keys').innerHTML=sequence.map(i=>'<li aria-label="'+noteName(i)+' '+pitches[i]+'">'+shortName(i)+'</li>').join('');
      $(get('.drill-name'),'span').textContent=drill()[2];
      progress();
      say('跟着青色光点，从'+place(sequence[0])+'开始。');
    }
    function advance(index){
      if(finished())return;
      const seq=drills();
      if(index!==seq[step]){
        say('刚才是'+noteName(index)+'，下一步试试'+noteName(seq[step])+' · '+place(seq[step])+'。');
        return;
      }
      step++;progress();
      if(finished()){
        done[scene.key+exercise]=true;remember('drills',done);
        const total=chapters.reduce((sum,c)=>sum+Number(!!done[c.key+0])+Number(!!done[c.key+1]),0);
        say('「'+drill()[0]+'」音序完成　·　七景已练 '+total+' / 14');
      }else say('第 '+(step+1)+' 音　'+describe(seq[step]));
    }
    bind('swap',()=>{exercise=1-exercise;drillInit()});
    bind('restart',drillInit);
    bind('tempo',()=>{
      slow=!slow;at('tempo').textContent=slow?'慢速':'常速';
      at('tempo').setAttribute('aria-pressed',String(slow));
      if(playing==='demo'){stopSequence();demo()}
    });
    function demo(){
      const seq=drills();
      let cursor=0;
      const events=seq.map((index,i)=>{
        const alt=i%2;
        let length=scene.key==='rain'?522:scene.key==='harvest'?365:137;
        let gap=scene.key==='rain'?655:scene.key==='snow'?847:565;
        if(exercise&&['snow','lantern','harvest'].includes(scene.key)){
          length=alt?850:130;
          gap=alt?1150:488;
        }
        if(exercise&&scene.key==='spring')gap=267;
        const factor=slow?1.45:1;
        const phrase=exercise&&scene.key==='rain';
        if(phrase){gap=530; length=470}
        const ev={index,at:Math.round(cursor),length:Math.round(length*(slow&&length>=300?1.29:1))};
        if(phrase&&i>0&&(seq[i-1]<3)===(index<3))ev.from=seq[i-1];
        cursor+=gap*factor;
        return ev;
      });
      if(playing!=='demo'){say('先听一遍，再照着光点试一试。');light(-1)}
      listen('demo',events,{
        onStep:n=>{
          Array.from(get('.drill-keys').children).forEach((el,i)=>el.classList.toggle('heard',i===n));
          light(seq[n]);
        },
        onEnd:()=>{
          get('.drill-keys').querySelectorAll('.heard').forEach(el=>el.classList.remove('heard'));
          progress();
          if(!finished())say('从'+place(seq[step])+'接着练。');
        }
      });
    }
    bind('demo',demo);
    function answerLine(){
      const n=pair?2:1;
      get('.quiz-answer').innerHTML=Array.from({length:n},(_,i)=>'<span>'+(
        answers[i]===undefined?'？':shortName(answers[i]))+'</span>').join('');
      at('question').hidden=!target.length;
      at('question').textContent=quiz>=5&&solved?'再来一轮':solved?'下一题':'换一题';
      $(at('quiz-play'),'span').textContent=target.length?'再听一遍':'听一听';
    }
    function newQuestion(){
      stopSequence();
      if(quiz>=5)quiz=0;
      solved=false;answers=[];
      const prev=target[0];
      const first=prev===undefined?Math.floor(Math.random()*5):(prev+1+Math.floor(Math.random()*4))%5;
      target=[first];
      if(pair)target.push((first+1+Math.floor(Math.random()*4))%5);
      answerLine();quizSound();
    }
    function quizSound(){
      if(!target.length){newQuestion();return}
      if(!solved)say(pair?'听完两个音，再依次按出它们。':'用五键或直接触碰乐器，找出刚才的声音。');
      const events=target.map((index,i)=>({index,at:i*811,length:320}));
      listen('quiz-play',events,{blind:true});
    }
    function guess(index){
      if(!target.length){say('先点「听一听」，再来找音。');return}
      if(solved)return;
      if(target[answers.length]===index){
        answers.push(index);solved=answers.length===target.length;
        if(solved){
          quiz++;
          say((quiz===5?'本轮五题都听出来了。':'答对了　'+quiz+' / 5　')+target.map(i=>noteName(i)+' · '+place(i)).join('，'));
        }else say('第一个音找到了，再听听第二个。');
      }else{
        const goal=target[answers.length];
        say(scene.key==='dragon'?'刚才敲的是'+noteName(index)+'，换个落点试试。':'刚才的'+noteName(index)+'比目标音'+(index<goal?'低':'高')+'，再试一次。');
      }
      answerLine();
    }
    function quizInit(){
      stopSequence();target=[];answers=[];quiz=0;solved=false;
      answerLine();
      at('pair').textContent=pair?'双音 ⇄':'单音 ⇄';at('pair').title='切换单音与双音听辨';
      say('先听，再找。每轮五题，可以反复听。');
    }
    bind('pair',()=>{pair=!pair;quizInit()});
    bind('quiz-play',quizSound);
    bind('question',newQuestion);

    function reading(){
      const read=get('.study-read');
      read.innerHTML='<div class="study-print"><img src="'+root+'views/'+scene.key+'.webp'+version+'" alt="'+scene.alt+'" width="368" height="848"></div>'+
        '<div class="study-prose"><h3>'+lesson.term+'</h3><p>'+lesson.caption+'</p>'+
        '<h3>听一听</h3><p>'+lesson.listen+'</p><div class="listen-links">'+
        lesson.pairs.map(([code,name,person])=>'<a href="https://www.bilibili.com/video/'+code+'/" target="_blank" rel="noopener noreferrer">'+
          '<b>'+name+'</b><span>'+person+'</span><span class="video-site">哔哩哔哩 ↗</span></a>').join('')+
        '</div><div class="study-related"><a class="study-search" href="/scores/search/?q='+encodeURIComponent(lesson.link)+'">找'+lesson.link+'谱 →</a>'+
        '<a class="study-search" href="/scores/events/?q='+encodeURIComponent(({dragon:'打击',spring:'筝'}[scene.key])||lesson.link)+'">找相关演出 →</a></div>'+
        '<p class="study-source">外部演奏在原站打开。画卷配乐和试奏音色来自 Sound 生成的音频，按键与奏法经过简化。</p></div>';
    }
    function resetNotes(){
      active=-1;held=null;notes.fill(0);light(-1);
      keys.forEach(b=>{b.classList.remove('is-held');delete b.dataset.strike});
    }
    function changeMode(name){
      silence();finishRecording();mode=name;resetNotes();
      playbackUI('');
      open.dataset.mode=mode;
      for(const b of open.querySelectorAll('[data-mode]')){
        const selected=b.dataset.mode===mode;
        b.setAttribute('aria-selected',String(selected));b.tabIndex=selected?0:-1;
      }
      get('#study-body').setAttribute('aria-labelledby','study-'+name);
      get('.study-play').hidden=mode==='listen';
      get('.study-read').hidden=mode!=='listen';
      for(const [part,tab]of [['free','free'],['steps','step'],['quiz','quiz']])get('.study-'+part).hidden=mode!==tab;
      if(mode==='listen'){reading();open.scrollTop=0;return}
      if(mode==='quiz')quizInit();
      if(mode==='step')drillInit();
      if(mode==='free'){
        recordingState();say(scene.trick);
      }
      if(!view&&at('busy').hidden&&at('reload').hidden)mount();
      resize();redraw();open.scrollTop=0;
    }
    const tabs=Array.from(open.querySelectorAll('[data-mode]'));
    tabs.forEach((b,i)=>{
      b.addEventListener('click',()=>{if(mode!==b.dataset.mode)changeMode(b.dataset.mode)});
      b.addEventListener('keydown',e=>{
        const step={ArrowRight:1,ArrowLeft:-1,End:tabs.length-1-i,Home:-i}[e.key];
        if(step===undefined)return;
        e.preventDefault();
        const next=tabs[(i+step+tabs.length)%tabs.length];next.focus();next.click();
      });
    });
    function select(index,first=false){
      silence();finishRecording();
      if(!first)api.change(index);
      scene=chapters[index];lesson=lessons[scene.key];pair=false;
      record=isSaved()||[];
      if(!Array.isArray(record))record=[];
      exercise=done[scene.key+0]&&!done[scene.key+1]?1:0;
      get('select').value=String(index);
      get('#study-name').textContent=scene.instrument;
      at('sub').textContent=lesson.sub;
      $(at('exit'),'span').textContent='回到'+scene.name;
      at('exit').setAttribute('aria-label','回到'+scene.name);
      open.dataset.key=scene.key;
      get('.study-page').style.setProperty('--picture','url("'+root+'views/'+scene.key+'.webp'+version+'")');
      get('.study-hint').textContent=lesson.tip;
      get('.study-marks').innerHTML=lesson.marks.map(m=>'<span>'+(scene.key==='harvest'?
        Array.from(m,code=>'<i class="'+(code==='●'?'closed':'open')+'"></i>').join(''):m)+'</span>').join('');
      keys=assignKeys(keybar);
      keys.forEach((button,i)=>button.setAttribute('aria-label',describe(i)));
      clearTimeout(confirmAgain);
      open.querySelectorAll('[data-confirm]').forEach(el=>delete el.dataset.confirm);
      at('reload').hidden=true;
      serial++;dispose();at('busy').hidden=false;
      changeMode(first?'free':mode);
      mount();
    }
    get('select').addEventListener('change',e=>{
      select(Number(e.target.value));
      if(mode!=='listen')unlockAndLoad();
    });
    bind('exit',()=>open.close());
    open.addEventListener('close',()=>{
      silence();finishRecording();serial++;dispose();
      document.documentElement.classList.remove('tutor-open');
      api.close();
      const cb=afterClose;afterClose=null;
      if(cb)cb();
    });
    document.addEventListener('visibilitychange',()=>{if(open.open&&!document.hidden)redraw()});
    return {
      get open(){return open.open},
      show(index,animated,initial){
        animation=animated;
        open.classList.toggle('still',!animation);
        document.documentElement.classList.add('tutor-open');
        open.showModal();select(index,true);
        if(initial!=='free')changeMode(initial);
        volume(api.volume());at('exit').focus({preventScroll:true});
      },
      motion(on){animation=on;open.classList.toggle('still',!animation);redraw()},
      canPlay:()=>mode!=='listen',flash,strike,release,volume,
      blur(){if(open.open){finishRecording();redraw()}}
    };
  };
})();
