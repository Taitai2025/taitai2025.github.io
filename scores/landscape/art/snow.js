/* Plum courtyard • a player seated behind an open silk screen.
   Snow, drifting blossom and the scholar's hands follow the same five notes. */
(() => {
  'use strict';
  const key='snow';
  const plate=ratio=>ratio<1.1?'snow-tall.webp':'snow-wide.webp';
  (window.GuoyueScenes ||= {})[key]=({ctx,asset})=>{
    const {sin,cos,min,max,abs,exp,sqrt,floor,PI}=Math,TAU=2*PI;
    let p=ctx,seed=71481813;
    const random=()=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/4294967296);
    const r=(a,b)=>a+random()*(b-a),choice=z=>z[floor(random()*z.length)];
    const wrap=(x,s)=>x-s*floor(x/s),clamp=x=>min(1,max(0,x));
    let w,h,W,A,L,U,sc,mob,house,dpr,img,art,wind=0,light=0,pluck=0;
    const flakes=[],petals=[],gusts=[],ripples=[],reflections=[];
    const ink='#1b2026',night='#151b22',edge='#8b613c',cream='#ffdc92';
    function path(d,col,border,width=1){
      const z=new Path2D(d);
      if(col){p.fillStyle=col;p.fill(z)}
      if(border){p.strokeStyle=border;p.lineWidth=width;p.stroke(z)}
      return z
    }
    const line=(d,c,b=1)=>path(d,null,c,b);
    function oval(x,y,rx,ry,c,angle=0){
      p.beginPath();p.ellipse(x,y,rx,ry,angle,0,TAU);p.fillStyle=c;p.fill()
    }
    function rect(x,y,b,h,c){p.fillStyle=c;p.fillRect(x,y,b,h)}
    function wash(x,y,X,Y,...colors){
      const g=p.createLinearGradient(x,y,X,Y);
      colors.forEach((c,i)=>g.addColorStop(i/(colors.length-1),c));return g
    }
    function stamp(x,y,width,height,m,fn,grained=false){
      const c=document.createElement('canvas');
      c.width=Math.ceil(width*m);c.height=Math.ceil(height*m);p=c.getContext('2d');
      p.scale(m,m);p.translate(-x,-y);p.lineJoin=p.lineCap='round';fn();
      if(grained){
        const sheet=p.getImageData(0,0,c.width,c.height),data=sheet.data;
        for(let j=0;j<data.length;j+=4){
          if(!data[j+3])continue;
          const k=(random()+random()+random()-1.5)*9.4;
          data[j]+=k;data[j+1]+=k;data[j+2]+=k*.94
        }
        p.putImageData(sheet,0,0)
      }
      p=ctx;
      return ()=>p.drawImage(c,x,y,width,height)
    }
    function halo(size,color){
      return stamp(-size,-size,size*2,size*2,1,()=>{
        const g=p.createRadialGradient(0,0,0,0,0,size);
        for(const [at,a] of [[0,'ff'],[.32,'a1'],[.69,'35'],[1,'00']])g.addColorStop(at,color+a);
        rect(-size,-size,size*2,size*2,g)
      })
    }
    function glow(cx,cy,rx,ry,stamp,opacity){
      p.save();p.translate(cx,cy);p.scale(rx*.01,ry*.01);p.globalAlpha*=clamp(opacity);stamp();p.restore()
    }
    function robes(){
      oval(-23,-74,68,7,'#3a261f');oval(-22,-79,58,7,'#702c22');
      // Low cushion, swept hem and folded legs.
      path('M-79 -78 Q-70 -87 -62 -110 L-58 -146 L-29 -136 L-16 -119 Q17 -112 21 -93 Q42 -93 52 -81 C37 -72 13 -79 -4 -78 Q-22 -74 -47 -78 Q-54 -75 -79 -78Z',wash(-47,-116,7,-76,'#19242a','#323333','#4c3d30','#262321'),night,1.56);
      line('M-72 -81 Q-54 -85 -56 -99 M-63 -79 Q-43 -86 -44 -101 M-49 -82 Q-31 -85 -23 -91 M-34 -80 Q-10 -84 6 -92 M14 -87 L24 -84 M12 -82 Q35 -79 44 -82','#92643c',1.1);
      // The far sleeve reaches over the strings.
      path('M-24 -167 Q-10 -168 -3 -159 Q2 -148 29 -131 Q37 -121 28 -103 Q22 -96 14 -98 Q-16 -107 -24 -128Z',wash(-12,-164,-16,-104,'#7e6747','#4c4b3b','#333237','#192129'),night,1.41);
      line('M-5 -152 Q-3 -143 15 -134 M-18 -144 Q-5 -119 19 -112 M18 -103 L24 -112','#987048',1.07);
      const robe=path('M-53 -167 Q-70 -160 -70 -136 Q-78 -125 -74 -105 Q-85 -85 -87 -79 Q-75 -74 -48 -87 L-43 -97 Q-28 -95 -11 -105 Q-5 -115 -10 -133 Q-10 -157 -15 -164 Q-30 -172 -53 -167Z',wash(-72,-120,-12,-153,'#1d2933','#304445','#536153','#957144'),ink,1.4);
      p.save();p.clip(robe);
      for(let i=0;i<550;i++)oval(r(-88,-9),r(-167,-79),r(.21,1.19),r(.16,.51),choice(['#f9d68639','#19232b5b']),r(-.64,.48));
      p.restore();
      path('M-72 -130 Q-61 -139 -54 -153 Q-58 -134 -59 -126 L-66 -95 L-70 -85 L-82 -79Z','#15252c70');
      line('M-82 -82 Q-74 -85 -67 -87 M-79 -94 L-72 -108 M-69 -123 Q-69 -148 -61 -151 M-60 -115 Q-65 -99 -65 -95 M-56 -124 Q-60 -115 -58 -106','#77806b',1.28);
      path('M-47 -169 Q-38 -178 -30 -168 L-18 -164 Q-16 -139 -29 -126 Q-33 -143 -47 -169Z','#bfa174','#252529',1.2);
      path('M-51 -169 Q-43 -159 -26 -150 L-20 -158 L-23 -150 L-29 -136 Q-45 -150 -54 -165Z','#305055',night,1.14);
      line('M-52 -166 Q-38 -149 -28 -147 L-23 -153 M-29 -139 Q-48 -154 -51 -160','#caad74',1.11);
      path('M-52 -116 Q-32 -110 -13 -124 L-11 -116 Q-33 -108 -52 -112Z','#8e3a26',night,.97);
      line('M-43 -114 Q-29 -114 -17 -119','#df853c',1.14)
    }
    function portrait(){
      // Tied hair and a plain wooden pin, cut in profile against the lamplight.
      path('M-45 -185 L-47 -163 L-31 -154 L-25 -181Z','#ac663d',ink,1.23);
      path('M-40 -197 Q-28 -204 -19 -195 Q-12 -191 -14 -182 L-9 -176 L-13 -174 L-13 -171 Q-15 -168 -16 -165 Q-17 -162 -28 -163 Q-40 -166 -41 -176Z',wash(-38,-180,-11,-177,'#905030','#ca7b42','#f4bd6b'),ink,1.26);
      path('M-54 -187 Q-52 -201 -41 -203 C-28 -207 -12 -202 -12 -190 Q-16 -193 -21 -193 L-25 -189 Q-28 -185 -30 -178 L-34 -184 L-39 -177 L-41 -165 Q-50 -168 -53 -174Z',wash(-52,-187,-22,-198,'#141d25','#242226','#332623'),night,1.11);
      path('M-50 -180 C-55 -165 -69 -174 -74 -159 Q-71 -163 -67 -162 Q-74 -157 -72 -144 Q-64 -164 -55 -159 Q-63 -154 -59 -139 Q-58 -151 -49 -156 Q-40 -159 -42 -177Z','#1b2127');
      path('M-50 -203 Q-59 -210 -54 -216 Q-49 -222 -41 -217 Q-36 -214 -37 -205 L-40 -199Z','#1d2224',night,1.11);
      path('M-54 -205 L-38 -207 L-37 -202 L-47 -199Z','#88432a',night,1.06);
      line('M-63 -204 L-28 -208','#251d1c',3.14);line('M-61 -205 L-28 -209','#d39b54',1.14);
      oval(-62,-204,2.7,1.98,'#c68c4a');
      line('M-43 -199 Q-25 -201 -19 -197 M-49 -192 Q-44 -201 -34 -201 M-49 -210 Q-52 -217 -45 -216 M-48 -175 Q-51 -166 -58 -165','#68513a',.94);
      path('M-32 -179 Q-40 -187 -39 -178 Q-37 -171 -31 -174Z','#be7643','#5a341e',.88);
      line('M-36 -178 L-34 -176 M-24 -182 Q-19 -184 -17 -181 M-23 -179 Q-18 -177 -16 -179 M-20 -170 L-15 -170','#4a271d',1.03);
      path('M-25 -171 Q-23 -168 -18 -167 L-12 -167 Q-17 -165 -18 -160 L-17 -150 Q-23 -152 -24 -158 Q-27 -151 -30 -149 Q-28 -159 -33 -169 L-30 -166 L-28 -159Z','#272220');
      line('M-24 -171 Q-17 -174 -13 -171 M-32 -178 Q-30 -169 -27 -166 M-27 -161 Q-25 -146 -29 -139','#35241e',1.28);
      line('M-31 -203 Q-15 -202 -13 -192 M-39 -207 Q-34 -215 -44 -218',cream,1.12)
    }
    function sleeve(){
      path('M-54 -165 Q-69 -161 -68 -147 C-70 -137 -62 -124 -55 -118 Q-38 -101 -17 -104 Q-9 -114 -14 -130 L-29 -138 Q-40 -163 -54 -165Z',wash(-61,-121,-36,-153,'#283638','#455352','#636c57','#ac8a58'),night,1.26);
      path('M-62 -149 Q-56 -123 -35 -119 L-21 -111 Q-40 -110 -53 -121 Q-64 -135 -62 -149Z','#23383a9c');
      line('M-53 -160 Q-47 -159 -42 -154 M-54 -153 Q-54 -143 -43 -135 M-53 -146 Q-35 -128 -26 -127 M-48 -128 Q-42 -126 -36 -125 M-47 -118 Q-41 -115 -33 -114 M-59 -122 Q-58 -115 -51 -112','#ac8e5a',1.12);
      path('M-28 -141 Q-22 -143 -16 -143 Q-7 -139 -4 -128 L-9 -103 Q-20 -100 -23 -106 Q-18 -119 -28 -141Z','#b99664',night,1.12);
      path('M-19 -140 Q-10 -137 -8 -126 L-13 -105 Q-18 -101 -19 -106 Q-15 -124 -19 -140Z','#41504b');
      line('M-17 -141 Q-8 -136 -5 -128 M-42 -156 L-38 -152 M-28 -140 L-20 -117','#fce2a3',1.12)
    }
    function table(){
      const lacquer=wash(-85,-123,-84,-99,'#3b1c15','#1e1b1b','#512921','#241815');
      path('M-85 -111 L88 -111 L87 -103 L78 -100 L76 -76 L77 -70 L61 -70 L59 -73 L65 -77 L65 -92 L59 -97 Q55 -102 48 -101 L-53 -101 L-64 -96 L-66 -76 L-62 -72 L-65 -70 L-79 -70 L-76 -92 L-80 -101 L-86 -103Z',lacquer,night,1.37);
      line('M-83 -105 L84 -105 M-72 -74 Q-75 -90 -68 -99 M71 -76 L71 -96 M50 -99 Q62 -99 63 -92 M-67 -99 Q-64 -91 -55 -99','#b26430',1.08);
      line('M-62 -97 Q-55 -89 -45 -97 Q-37 -90 -21 -97 Q0 -91 25 -97 Q45 -90 51 -97 Q56 -90 65 -97',night,2.33);
      // Seven strings, pearl markers and the constricted waist of the qin.
      path('M-86 -125 L-77 -128 L-66 -127 L-62 -125 L-44 -125 L-39 -127 L67 -126 L73 -124 L82 -125 L88 -123 L87 -116 Q82 -111 65 -113 L-72 -113 L-86 -115Z',wash(0,-128,0,-111,'#573222','#2d1916','#652f21','#211917'),night,1.22);
      for(let j=0;j<7;j++)line('M-78 '+(-126+j*1.24)+' L79 '+(-124.8+j*.97),j%2?'#a57145':'#ffda89',.42);
      for(const v of [1/8,1/6,1/5,1/4,1/3,2/5,1/2,3/5,2/3,3/4,4/5,5/6,7/8]){
        oval(-77+156*v,-116.23,1.28,.91,'#fbe7a8')
      }
      rect(-78,-127,2.26,13.26,'#281711');rect(-77,-127,.81,12,cream);
      line('M73 -125 L73 -115 M81 -123 L81 -116','#d7914b',1.72);
      for(let i=0;i<6;i++)line('M'+(-76+i*2)+' -113 l-2 13','#cb7b35',.96);
      // Incense stand, pierced bronze cover and a single ember.
      rect(88,-99,18,3,'#3b251e');rect(91,-97,2.7,20,'#392720');rect(103,-97,2.7,20,'#392720');
      line('M90 -91 L104 -91','#835136',1.61);
      oval(97,-102,7.12,2.1,'#322421');
      path('M87 -114 Q78 -114 86 -107 L90 -104 Q92 -100 102 -102 L107 -107 Q115 -113 106 -114 L106 -117 Q96 -126 89 -116Z','#37312a',night,.91);
      line('M88 -114 Q97 -112 106 -114 M92 -105 L102 -105 M90 -109 Q94 -106 98 -108','#bc8d52',1.01);
      oval(97,-120,2.12,2.73,'#4e3423');oval(97,-121,1,1,'#ffad4a')
    }
    function lantern(){
      // The warm centre is seen through vermilion silk and fine bamboo ribs.
      path('M-10 33 C-29 39 -29 73 -12 81 Q0 84 12 81 C29 73 29 39 10 33Z',wash(-22,45,23,51,'#70201b','#db4920','#ffa435','#e34319','#92221a'),'#652415',1.3);
      const g=p.createRadialGradient(0,55,1,0,55,24);g.addColorStop(0,'#ffef9e');g.addColorStop(.53,'#ffb42aab');g.addColorStop(1,'#fa401900');
      oval(0,56,24,26,g);
      for(let j=-3;j<=3;j++){
        const x=j*3.24;
        line('M'+x+' 34 C'+(x*2.54)+' 46 '+(x*2.53)+' 72 '+x+' 81','#8f391d9f',.91)
      }
      for(let j=0;j<3;j++){
        const a=37+j*1.6,b=75+j*1.9;
        line('M-15 '+a+' Q0 '+(a+4)+' 15 '+a+' M-16 '+b+' Q0 '+(b+4)+' 16 '+b,'#ffd56a',.84)
      }
      rect(-11,28,22,6.87,'#402723');rect(-13,31.61,26,3.12,'#bc7834');
      rect(-12,80,24,6,'#652718');rect(-11,82,22,1.63,'#ffc458');
      line('M0 1 L0 29','#2d2522',2);
      oval(0,24,3.86,4.11,'#ac3521');oval(0,88,3.91,4.25,'#e48627')
    }


    function prepareBrushes(){
      const k=max(2,min(3.6,dpr*sc*house*1.72));
      return {
        robes:stamp(-95,-187,159,127,k,robes,true),
        portrait:stamp(-85,-227,87,97,k,portrait,true),
        sleeve:stamp(-75,-173,83,78,k,sleeve,true),
        table:stamp(-93,-137,210,80,k,table,true),
        lantern:stamp(-32,-3,64,99,k,lantern,true),
        amber:halo(100,'#ffac48'),flame:halo(100,'#fff291'),
        snow:halo(100,'#f7fdff'),smoke:halo(100,'#fff1c4'),
        petals:[['#882239','#ce4850','#ea745e'],['#b02533','#ed4b47','#ff9275'],['#a32d40','#f47576','#ffb398']].map(([a,b,c])=>
          stamp(-12,-10,24,19,1.5,()=>{
            path('M-9 1 Q-6 -7 3 -6 Q12 -5 8 1 Q6 6 -2 5 Q-6 4 -9 1Z',wash(-7,1,7,-3,a,b,c));
            line('M-8 1 Q-4 -1 3 -2',c,.62);
            line('M-7 1 Q-4 4 2 4',a,.61)
          }))
      }
    }
    function player(t,energy,levels,fixed){
      p.save();p.translate(0,754);p.scale(house,house);
      const flicker=.045*cos(t*4.36)+.024*sin(t*7.23);
      glow(-8,-153,181,108,art.amber,.17+light*.28+flicker);
      const shift=.012*sin(t*1.61)+.016*light;
      p.save();p.translate(-41,-95);p.rotate(shift);p.translate(41,95);
      art.robes();
      p.save();p.translate(-32,-169);p.rotate(.061*sin(t*1.32)+.083*pluck);p.translate(32,169);art.portrait();p.restore();
      const reach=45+12*sin(.86*t)+7*cos(1.47*t)+9*(levels[4]-levels[0]);
      const wristY=-133-3.8*pluck-1.51*sin(2.65*t);
      // Silk cuff and wrist follow the slide of the stopping hand.
      path('M-13 -157 Q-3 -152 7 -140 Q'+(reach-16)+' -141 '+(reach-5)+' '+(wristY-5)+' L'+(reach+2)+' '+(wristY+7)+' Q'+(reach-2)+' -105 '+(reach-8)+' -100 Q14 -92 -6 -116Z',wash(25,-154,13,-111,'#99754a','#646344','#31383c'),ink,1.23);
      line('M-4 -148 Q3 -136 '+(reach-12)+' '+(wristY+1)+' M4 -128 Q12 -119 '+(reach-8)+' '+(wristY+7),'#b4925d',1.21);
      path('M'+(reach-7)+' '+(wristY-6)+' q9 -1 12 8 l-5 22 l-6 5 q3 -21 -1 -35Z','#c8a472',ink,1.09);
      p.save();p.translate(-51,-147);p.rotate(-.073*pluck+.025*sin(t*3.17));p.translate(51,147);art.sleeve();p.restore();
      p.restore();
      art.table();
      const threadLight=max(.08,energy*.61+pluck*.53);
      p.save();p.globalAlpha=clamp(threadLight);
      for(let i=0;i<7;i++){
        const y=-125.4+i*1.22;
        p.strokeStyle='#ffe39c';p.lineWidth=.68;p.beginPath();p.moveTo(-76,y);
        p.quadraticCurveTo(-12,y+sin(t*31+i*1.31)*pluck*1.73,74,y+.16);p.stroke()
      }
      p.restore();
      p.save();p.translate(reach,wristY);
      path('M-1 -2 Q6 -4 12 1 L20 6 Q20 9 16 7 L12 6 L13 9 L10 11 L5 6 L1 6Z','#dd9852','#543220',1.1);
      line('M12 3 L15 8 M8 4 L10 8 M5 3 L6 7','#95512c',1.05);
      line('M1 -2 L8 -2 L17 4',cream,1.03);p.restore();
      const strum=pluck*3.9+sin(t*4.51)*1.27;
      p.save();p.translate(-8+2.8*sin(t*1.31),-132-strum);
      path('M-4 -3 Q5 -9 13 -3 L17 3 Q15 6 12 3 L9 2 L11 8 L8 10 L4 5 Q0 6 -4 3Z','#df9b56','#46281d',1.07);
      line('M3 0 L6 4 M8 -1 L10 4 M12 -2 L14 2','#88502f',1);
      line('M-3 -3 Q5 -8 10 -4',cream,1.12);p.restore();
      // An incense plume grows faint as it rises into the silk screen.
      for(let i=0;i<23;i++){
        const v=wrap(i/23+t*.23,1),x=97-v*(8+10*wind)+sin(v*9-t*1.2)*6*v;
        glow(x,-122-58*v,1+v*10,3+v*5,art.smoke,.29*(1-v))
      }
      glow(97,-121,7,7,art.flame,.53+flicker);
      for(const d of [-1,1]){
        const sway=sin(t*1.27+d*.6)*.033-.071*wind-.056*pluck;
        p.save();p.translate(253*d,-264);p.rotate(sway);art.lantern();
        p.save();p.translate(0,88);p.rotate(sin(t*2.1+d)*.078+.61*sway);
        path('M-1 1 Q-6 3 -6 16 L-5 28 L-3 24 L-2 29 L0 27 L3 29 L4 25 L6 26 L5 9 Q2 1 -1 1Z','#bd3620','#742819',1.06);
        line('M-3 7 L-3 22 M2 7 L3 25','#ffd075',.91);p.restore();
        const a=light*(d<0?.83:.62)+levels[d<0?1:3]*.21;
        glow(0,56,75+26*a,76+28*a,art.amber,.42+.34*a+flicker);
        glow(0,57,22,31,art.flame,.28+.62*a);p.restore()
      }
      p.restore()
    }
    function prepareSnow(){
      flakes.length=petals.length=reflections.length=gusts.length=ripples.length=0;
      const visible=U-L;
      for(let i=0;i<min(1300,visible*.56+118);i++){
        let depth=random()**1.42;
        flakes.push({x:r(L-120,U+90),y:r(-66,1266),phase:r(0,TAU),speed:r(15,34)+42*depth,
          z:depth,diameter:r(.41,1.12)+depth*1.49,opacity:r(.37,.93)})
      }
      for(let i=0;i<(mob?16:31);i++){
        const top=mob?r(283,501):r(225,502);
        petals.push({top,x:mob?r(-260,14):r(-956,-409),s:random(),
          drift:r(.61,1.22),k:r(.31,.94),phase:r(-4,6),color:floor(r(0,3))})
      }
      for(let i=0;i<308;i++){
        const uv=r(-1,1),x=uv*(mob?174:319);
        reflections.push({x,y:r(926,1132),z:r(.21,1.28),phase:r(-5,5),len:r(2,28)})
      }
    }
    function pond(t){
      // Broken lantern reflections and the flower-ring where a gust returns.
      p.fillStyle='#ffd78a';
      for(const q of reflections){
        p.globalAlpha=(.09+.05*light+.07*sin(q.phase+t*2.1))*q.z;
        p.fillRect(q.x+6*cos(t*1.85+q.phase),q.y+.74*sin(t*1.63+q.phase),q.len,q.z)
      }
      p.globalAlpha=1;
      for(const e of ripples){
        const age=t-e.at;
        if(age<0)continue;
        p.save();p.translate(e.x,e.y);
        for(let j=0;j<3;j++){
          const a=age-j*.24;
          if(a<=0||a>3.1)continue;
          const radius=(61+e.v*32)*sqrt(a)*.89;
          p.globalAlpha=clamp((1-a/3.1)*e.v);
          p.lineWidth=1.17-.56*a/3.1;p.strokeStyle=j===1?'#ffcc8a':'#cadbe5';
          for(let k=0;k<5;k++){
            p.beginPath();let z=k*TAU/5+.15*j;
            p.ellipse(0,0,radius,.149*radius,0,z,z+.82+.32*sin(t*.74+j*2+k));p.stroke()
          }
        }
        p.restore()
      }
    }
    function squall(t,pointer){
      const width=U-L+244;
      const px=pointer.active?L+(U-L)*pointer.x:-9999;
      const py=pointer.active?600+(pointer.y-.5)*h/sc:-9999;
      p.fillStyle='#f4f8f9';
      for(const f of flakes){
        const limb=f.z+.19,freq=.49+f.z*.44;
        let x=L-122+wrap(f.x-L+122+t*(7+f.z*13)+limb*(19*sin(t*freq+f.phase)+14*cos(t*.39+f.phase))+.22*wind*limb*51,width);
        let y=-39+wrap(f.y+32+t*f.speed+limb*7*sin(t*.67+f.phase),1275);
        if(pointer.active){
          const dx=x-px,dy=y-py,d2=dx*dx+dy*dy;
          if(d2<53000){
            const q=.29*(1-d2/53000)*limb;
            x-=dy*q;y+=dx*q
          }
        }
        for(const e of gusts){
          const u=t-e.at;
          if(u<0||u>2.46)continue;
          const dx=x-e.x-54*u,dy=y-e.y+37*u,d2=dx*dx+dy*dy;
          if(d2>83000)continue;
          const q=limb*e.v*sin(u*1.276)*(1-d2/83000);
          x-=dy*q*.96;y+=(dx*.77-89)*q
        }
        if(x<L-6||x>U+6||y< -15||y>1217)continue;
        const z=f.diameter;
        p.globalAlpha=f.opacity*(.67+.21*sin(f.phase+t*1.17)+f.z*.11);
        if(f.z<.33){p.fillRect(x,y,z*1.24,z*1.37);continue}
        if(f.z>.925){
          p.save();p.translate(x,y);p.scale(z*.036,z*.039);art.snow();p.restore()
        }else{
          p.beginPath();p.ellipse(x,y,z*.74,z,-.28+.4*cos(f.phase+t),0,TAU);p.fill()
        }
      }
      p.globalAlpha=1
    }
    function petal(x,y,scale,turn,spin,col,a){
      if(x<L-23||x>U+23||y< -25||y>1233)return;
      p.save();p.translate(x,y);p.rotate(turn);
      p.scale(scale,scale*(.17+.84*abs(sin(spin))));
      p.globalAlpha=clamp(a);art.petals[col]();p.restore()
    }
    function blossomWind(t){
      for(const m of petals){
        const v=wrap(m.s+t*m.drift*.053,1);
        const y=m.top+v*(904-m.top)+27*sin(t*.94+m.phase)+v*v*126;
        const x=m.x+v*(mob?361:703)+46*cos(v*9+m.phase)+wind*33+19*cos(t*1.46+m.phase);
        petal(x,y,m.k*(mob?.74:1),t*.91+m.phase+sin(t*1.81+m.phase),t*2.81+m.phase,m.color,.85*clamp(v*7)*clamp((1-v)*6))
      }
      for(const gust of gusts){
        const age=t-gust.at;
        for(const flower of gust.spray){
          const u=age-flower.wait;
          if(u<0||u>3.8)continue;
          const k=1-exp(-2.91*u),twirl=flower.phase+2.32*u;
          const x=gust.x+u*flower.dx+k*(flower.side+flower.rad*cos(twirl))+13*sin(u*1.5);
          const y=gust.y-flower.lift*(1-exp(-2.44*u))+55*u*u+k*flower.rad*sin(twirl)*.61;
          petal(x,y,flower.s*(.46+.53*k),flower.phase+u*flower.rate,flower.phase+u*3.71,flower.c,clamp(u*8)*clamp((3.8-u)*1.46))
        }
      }
    }
    function resize(width,height,pixelRatio){
      w=width;h=height;dpr=pixelRatio||1;mob=w/h<1.1;W=mob?1360:2760;A=mob?.53:.6;house=mob?.61:1.03;
      sc=max(w/W,h/1200);L=-w*A/sc;U=L+w/sc;
      img=asset(plate(w/h));seed=71481813;art=prepareBrushes();prepareSnow()
    }
    function press({x,y,time,index,velocity}){
      const X=L+x*(U-L),Y=600+(y-.5)*h/sc,v=.37+velocity*.63;
      if(gusts.length>0&&time-gusts[gusts.length-1].at<.078)return;
      const spray=[];
      for(let i=0;i<floor(5+v*6);i++){
        spray.push({phase:r(0,TAU),wait:i?r(.01,.231):0,dx:r(23,92)*(mob?.63:1),
          side:r(-59,47),rad:r(19,79),lift:r(67,154)+index*9,s:r(.45,1.08)*(mob?.78:1),
          rate:r(1.88,4.11),c:floor(r(0,3))})
      }
      gusts.push({at:time,x:X,y:Y,v,spray});
      ripples.push({at:time+(Y<877?.36:0),x:X,y:Y<877?942+index*31:Y,v});
      if(gusts.length>7)gusts.shift();if(ripples.length>6)ripples.shift()
    }
    function draw({time,dt,still,energy,notes,pointer}){
      p.translate(w*A,h*.5);p.scale(sc,sc);p.translate(0,-600);
      p.drawImage(img,-W*A,0,W,1200);p.lineJoin=p.lineCap='round';
      const t=still?0:time;
      if(still){wind=light=pluck=0;gusts.length=ripples.length=0}
      else{
        while(gusts.length&&time-gusts[0].at>4.22)gusts.shift();
        while(ripples.length&&time-ripples[0].at>3.75)ripples.shift();
        const latest=gusts[gusts.length-1],u=latest?max(0,t-latest.at):88;
        pluck=exp(-3.86*u)*sin(11.76*u);
        light+=(max(energy,.97*exp(-u*2.14))-light)*(1-exp(-10.13*dt));
        wind=.13+.21*sin(t*.71)+exp(-1.2*u)*sin(u*3.41)*1.43+.24*light
      }
      pond(t);player(t,still?0:energy,still?[0,0,0,0,0]:notes,still);
      squall(t,still?{active:false}:pointer);blossomWind(t)
    }
    function destroy(){flakes.length=petals.length=reflections.length=gusts.length=ripples.length=0;art=img=null}
    return {resize,draw,press,destroy}
  };
  window.GuoyueScenes[key].assets=ratio=>[plate(ratio)]
})();
