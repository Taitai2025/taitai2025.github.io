/* 上元灯市 · 琵琶
 * Lantern-makers lead a gilt paper carp through an evening market.
 * Its articulated fins and tail move around the bamboo carrying pole.
 */
(() => {
  'use strict';
  const key='lantern';
  const sizeFor=r=>r<.755?560:r<1.413?1140:r<2.091?1800:2440;
  const source=W=>'lantern-'+W+'.webp';
  const {PI,cos,sin,min,max,abs,pow,floor,sqrt,atan2,hypot}=Math;
  const tau=PI*2,clamp=(u,a=0,b=1)=>min(max(u,a),b);
  const wave=x=>x-floor(x),smooth=u=>u*u*(3-2*u),ease=(a,b,u)=>smooth(clamp((u-a)/(b-a)));
  const ink='#161124',amber='#ffbe52',gold='#ffe693',red='#db3621';
  (window.GuoyueScenes ||= {})[key]=({ctx,asset})=>{
    let c=ctx,W,h,w,dy,dx,sx,sy,s,t=0,tall,V,stock,drift=0,wind=0,bright=0;
    let lamps=[],garlands=[],releases=[];
    const paths=new Map(),sprites=new Map();
    const path=(d,C,r=0)=>{
      let p=paths.get(d);
      if(!p){p=new Path2D(d);paths.set(d,p)}
      if(r){c.lineWidth=r;c.strokeStyle=C;c.stroke(p)}
      else {c.fillStyle=C;c.fill(p)}
      return p
    };
    function poly(L,C,r=0){
      c.beginPath();c.moveTo(L[0][0],L[0][1]);
      for(let j=1;j<L.length;j++)c.lineTo(L[j][0],L[j][1]);
      if(r){c.lineWidth=r;c.strokeStyle=C;c.stroke()}
      else{c.fillStyle=C;c.fill()}
    }
    function line(x,y,u,v,C,r=1){
      c.beginPath();c.moveTo(x,y);c.lineTo(u,v);c.lineWidth=r;c.strokeStyle=C;c.stroke()
    }
    function oval(x,y,a,b,C,v=0){
      c.beginPath();c.ellipse(x,y,a,b,v,0,tau);c.fillStyle=C;c.fill()
    }
    function box(x,y,a,b,C){c.fillStyle=C;c.fillRect(x,y,a,b)}
    function at(x,y,s=1,R=0){
      c.save();c.translate(x,y);
      if(R)c.rotate(R);
      if(s!==1)c.scale(s,s)
    }
    function grad(a,b,...L){
      const g=c.createLinearGradient(0,a,0,b);
      L.forEach((q,i)=>g.addColorStop(i/(L.length-1),q));return g
    }
    function rad(x,y,r,...L){
      const g=c.createRadialGradient(x,y,0,x,y,r);
      L.forEach((q,i)=>g.addColorStop(i/(L.length-1),q));return g
    }
    function sprite(tag,x,y,a,b,res,draw){
      if(sprites.has(tag))return sprites.get(tag);
      const v=document.createElement('canvas');
      v.width=Math.ceil(res*a);v.height=Math.ceil(res*b);
      const current=c;
      c=v.getContext('2d');
      c.setTransform(res,0,0,res,-x*res,-y*res);
      c.lineCap='round';c.lineJoin='round';
      draw();c=current;
      const q={v,x,y,a,b};sprites.set(tag,q);return q
    }
    function glow(x,y,a,b,C,A){
      if(A<.008||a<.05||b<.05)return;
      const glowSprite=sprite(C,-1,-1,2,2,80,()=>{
        box(-1,-1,2,2,rad(0,0,1,C,C+'c6',C+'60',C+'19',C+'00'))
      });
      c.save();c.globalAlpha*=clamp(A);c.drawImage(glowSprite.v,x-a,y-b,a*2,b*2);c.restore()
    }
    function stamp(q){
      // Keep fine ribs legible when a distant lantern is only a few pixels wide.
      const m=c.getTransform();
      const need=q.a*sqrt(m.a*m.a+m.b*m.b);
      let z=q.v,l=0;
      q.levels ||= [];
      while(z.width>max(20,need*2.23)){
        if(!q.levels[l]){
          const b=document.createElement('canvas');
          b.width=Math.ceil(z.width/2);b.height=Math.ceil(z.height/2);
          const p=b.getContext('2d');p.imageSmoothingQuality='high';
          p.drawImage(z,0,0,b.width,b.height);q.levels[l]=b
        }
        z=q.levels[l++]
      }
      c.drawImage(z,q.x,q.y,q.a,q.b)
    }
    function flecks(x,y,a,b,n,C,A){
      let k=9392732;
      for(let j=0;j<n;j++){
        k=Math.imul(k,1664525)+1013904223>>>0;
        const u=(k&1023)/1024,v=(k>>10&1023)/1024,f=(k>>20&1023)/1024;
        c.globalAlpha=A*(.31+.69*f);box(x+u*a,y+v*b,.2+.67*f,.27+.64*u,C)
      }
      c.globalAlpha=1
    }
    function resize(width,height){
      h=height;w=width;W=sizeFor(w/h);
      stock=asset(source(W));tall=W===560;
      const fit=w/h*1000/W;
      sx=max(.954,fit)*h/1000;sy=clamp(fit/1.091,1,1.194)*h/1000;
      dx=(w-W*sx)*.523;dy=(h-1000*sy)*.446;
      V=W*(tall?.46:W===1140?.499:.543);
      s=tall?.729:W===1140?.912:W===2440?1.103:1;
      lamps=[];garlands=[];
      festoon()
    }
    // Paper over bamboo ribs beneath two lacquered caps.
    function glass(kind){
      return sprite('lamp'+kind,-54,-67,108,134,2.4,()=>{
        const oct=kind===1,warm=kind===2;
        const H=oct?57:warm?47:41;
        const fill=rad(-5,8,61,'#fffbb8','#ffca4a',warm?'#f88c26':'#ff5b18',warm?'#ec4711':'#d7190b',warm?'#ad220f':'#6c131a');
        if(oct){
          const d='M-30 -57L30 -57L45 -42L42 39L28 57L-26 57L-42 38L-45 -42Z';
          path(d,fill);path(d,'#7c1616',2.63);
          path('M-32 -52L-22 -42L-20 38L-27 56M29 -55L22 -42L20 38L28 54M-44 -42L-21 -39L23 -39L43 -42M-42 39L-19 37L22 37L42 39','#a92317',2.12);
          path('M-31 -55L-20 -44L-18 39L-26 55M26 -54L20 -43L18 38L25 52M-43 -43L-23 -41L22 -41L44 -44M-41 40L-19 39L23 39L41 40','#ffbb3f',1.1);
          path('M-15 -35L14 -35L14 33L-14 33Z','#ffd25689',1.23);
          for(let d of [-1,1]){
            at(0,0);c.scale(d,1);
            path('M25 -36L40 -39L39 35L25 34Z','#ff7d2364');
            path('M32 14L26 -2L32 -18L38 -2Z','#ffd154',1.4);
            oval(32,-2,2.73,4.7,'#f4551e');c.restore()
          }
          path('M-13 29Q-6 16 -4 8Q-5 2 6 -7Q6 -12 13 -18M-3 5L-7 -3L-13 -6M1 -3L2 -15M-7 19L5 13L9 8M-6 16L-12 13','#a82b18',1.86);
          for(const [x,y] of [[-8,-6],[8,-11],[1,-17],[8,8],[-11,11]]){
            for(let i=0;i<5;i++)oval(x+3.7*cos(i*tau/5),y+3.7*sin(i*tau/5),2.5,2.05,'#da381c',i*tau/5);
            oval(x,y,1.71,1.61,'#fff398')
          }
          for(let i=-3;i<=3;i++){
            const x=i*7;
            poly([[x,-41],[x-2.5,-51],[x+2.72,-51]],'#ff9c32');
            poly([[x,41],[x-3,52],[x+2.98,52]],'#fbb342')
          }
        }else{
          const h=H;
          c.beginPath();c.moveTo(-19,-h);
          c.bezierCurveTo(-59,-h+7,-60,h-9,-19,h);
          c.lineTo(19,h);c.bezierCurveTo(60,h-8,59,-h+5,19,-h);
          c.lineTo(-19,-h);c.fillStyle=fill;c.fill();c.save();c.clip();
          for(let y=-h+3;y<=h;y+=3.72)line(-51,y,51,y+.13,'#ffea7930',.78);
          for(let f=-1;f<=1.01;f+=.221){
            const a=f*1.48;
            c.beginPath();c.moveTo(f*23,-h);
            c.bezierCurveTo(a*43,-h+7,a*43,h-9,f*23,h);
            c.strokeStyle='#9a130eaf';c.lineWidth=1.4;c.stroke();
            c.beginPath();c.moveTo(f*23+1.3,-h);
            c.bezierCurveTo(a*43+1.3,-h+7,a*43+1.3,h-9,f*23+1.3,h);
            c.strokeStyle='#ffca445f';c.lineWidth=.92;c.stroke()
          }
          for(let side of [-1,1]){
            at(0,h*side);c.scale(1,-side);
            path('M-45 20Q0 14 45 20L45 6L-45 6Z','#b6161543');
            path('M-45 16Q0 10 45 16M-45 19Q0 13 45 19','#ffbc37',1.12);
            for(let j=-3;j<=3;j++){
              const x=j*10;
              poly([[x-4,6],[x,11],[x+4,6],[x,4]],'#ffbd3c')
            }
            c.restore()
          }
          if(warm){
            for(let j=0;j<10;j++){
              const a=j*tau/10;
              oval(10*cos(a),10*sin(a),5.3,2.54,'#ee842d99',a)
            }
            oval(0,0,3.91,3.61,'#fffa9d')
          }
          c.restore()
        }
        c.save();
        if(oct){
          c.clip(new Path2D('M-30 -57L30 -57L45 -42L42 39L28 57L-26 57L-42 38L-45 -42Z'))
        }else{
          c.beginPath();c.ellipse(0,0,47,H,0,0,tau);c.clip()
        }
        flecks(-46,-56,92,112,1931,'#922218',.4);
        flecks(-46,-56,92,112,1341,'#fff7a5',.38);c.restore();
        for(let f of [-1,1]){
          at(0,H*f);c.scale(1,-f);
          const b=oct?31:21;
          box(-b,-3,2*b,6,'#681323');
          box(-b+.7,-3.2,2*b-1.4,1.17,'#ffad36');
          box(-b-1,2.7,2*b+2,1.86,'#ffb244');
          box(-b+3.5,-6.4,2*b-7,3.4,'#a0311a');
          box(-b+4,-7,2*b-8,1.42,'#ff9a27');
          for(let j=-b+3;j<b;j+=5.8)oval(j,.2,1.14,1.18,'#ffbe43');
          c.restore()
        }
      })
    }
    function trim(x,y,b,q,C){
      at(x,y,b,.073*sin(q)+.052*wind);
      line(0,0,0,8,'#972024',1.66);
      oval(0,6.4,3.1,2.72,'#f89128');oval(0,6.38,1.45,1.39,'#ffde67');
      line(0,8,0,14,'#ab2122',1.5);
      const X=sin(q*.83)*3+wind*2;
      poly([[-1,12],[-3.82,18],[-4.1+X,33],[-6.59+X,47],[X,43],[X+4.19,45],[X+4.2,31],[3.8,17],[1,12]],C);
      for(let j=-2;j<=2;j++){
        poly([[.6*j,14],[1.73*j,23],[2.31*j+X,35],[2.43*j+X+sin(q+j)*1.31,44+sin(q+j)*3.1]],j%2?'#f84518':'#ff9d29',.84)
      }
      box(-3.62,17,7.37,1.98,'#ffb644');c.restore()
    }
    function lantern(x,y,r,kind,q,flare,tilt,fringe=true){
      if(r<.62)return;
      const gl=1+.083*sin(t*3.64+q)+.17*flare;
      glow(x,y,r*4.38,r*4.49,'#ff320c',.31*gl+.21*flare);
      glow(x,y,r*2.36,r*2.29,'#ff6613',.48*gl+.24*flare);
      at(x,y,r/48,tilt);
      stamp(glass(kind));
      if(fringe){
        trim(0,kind===1?63:kind===2?52:47,1.02,q+t*1.8,'#991c18');
        if(kind===1&&r>22){
          trim(-39,40,.731,q+t*1.83+.31,'#d82117');trim(39,40,.71,q+t*1.86+.63,'#d82117')
        }
      }
      c.restore();
      glow(x,y+r*.08,r*1.18,r*1.23,'#ffb32c',.088*gl+.4*flare);
      glow(x,y+r*.06,r*.88,r*.89,'#ffef91',.12*gl+.4*flare)
    }
    function chain(x0,y0,x1,y1,curve,count,wide,phase){
      const L=[],base=lamps.length;
      for(let j=0;j<=36;j++){
        const u=j/36;
        L.push([x0+(x1-x0)*u,y0+(y1-y0)*u+4*u*(1-u)*curve])
      }
      garlands.push(L);
      for(let i=0;i<count;i++){
        const k=(i+.615)/count,u=1-pow(1-k,1.23);
        const x=x0+(x1-x0)*u,y=y0+(y1-y0)*u+4*u*(1-u)*curve;
        const r=wide*(1.07-.84*u),kind=(i+phase)%3;
        lamps.push({x,y,r,kind,phase:i*.85+phase*1.7,drop:r*(kind===1?2.36:2.15),kick:0,index:(i+base)%5})
      }
    }
    function festoon(){
      const x0=-dx/sx,aw=w/sx;
      const l=x0-.023*aw,r=x0+1.019*aw;
      if(tall){
        chain(l,254,W*.299,401,12,2,30,0);
        chain(r,201,W*.737,358,14,2,33,1)
      }else{
        chain(l,221,V-.187*W,382,15,W>1341?5:4,45*s,0);
        chain(r,26,V+.145*W,339,29,W>1361?5:4,53*s,1)
      }
    }
    function awnings(notes,pointer){
      for(const L of garlands){
        poly(L,'#351726',2.91*s);poly(L,'#bd633ba3',.66*s)
      }
      for(const a of lamps){
        const {x,y,phase:q,r,drop,index,kind}=a;
        const light=clamp(.22*bright+.87*notes[index]+a.kick*.54+.12*cos(q+t*2.97));
        const angle=.039*sin(t*1.31+q)+.024*sin(.93*t+q*.71)+a.kick*.142*sin(t*4.73+q)+wind*.038;
        const X=x+drop*sin(angle),Y=y+drop*cos(angle);
        line(x,y,X,Y,'#421524',r*.045+.28);
        line(x+.43,y,X+.43,Y,'#fb982caa',r*.013+.12);
        oval(x,y,2.51*s,2.33*s,'#973720');
        lantern(X,Y,r,kind,q,light,-angle);
      }
    }
    function skyLamp(x,y,r,angle,type,fire){
      const red=type%3!==2;
      const K=red?'#ff4213':'#ff9321';
      const sun=red?'#ffc241':'#ffee8b';
      glow(x,y,r*4.2,r*4.2,K,.42+.24*fire);
      glow(x,y+r*.42,r*2.26,r*2.51,'#ff9f22',.54+.29*fire);
      at(x,y,r/20,angle);
      if(r<4.1){
        path('M-19 -21Q0 -27 19 -21L13 18L-14 18Z',red?'#ff8f2f':'#ffd465');
        path('M-13 18L-10 1L10 1L13 18Z','#fff095');c.restore();return
      }
      const skin=grad(-22,23,red?'#bb1c12':'#c05823',red?'#e43813':'#f0882c',K,sun,'#ffe859');
      path('M-18 -22Q-14 -25 -6 -25L12 -24L19 -18L20 -3L14 18Q2 23 -13 19L-19 3Z',skin);
      path('M-18 -21L-9 -24L-10 -1L-6 20L-13 19L-19 2Z','#af141352');
      path('M8 -23L11 0L6 19L13 18L20 -2L19 -17L15 -22Z','#f69a265e');
      path('M-18 -22Q-14 -25 -5 -25L12 -24L19 -18M-18 -21L-10 -17Q-3 -16 19 -18M-9 -17L-10 -1L-6 20M9 -16L11 -2L6 20','#ffc84caa',.73);
      path('M-18 -22L-19 3L-13 18M19 -18L20 -3L14 18','#fc7024',.79);
      if(r>8){
        for(let j=0;j<7;j++){
          const h=j*4.6-15;
          line(-17,h,15,h+.34,'#fdda7b36',.56)
        }
        for(let j=0;j<5;j++){
          let a=j*tau/5;
          oval(3.71*cos(a),-5+3.71*sin(a),2.38,1.47,'#faab3e9d',a)
        }
        oval(0,-5,1.18,1.18,'#ffd769')
      }
      oval(.44,19,13.5,2.99,'#c54715');
      oval(.41,18.83,11.9,2.23,'#ff8627');
      glow(0,11,17,20,'#ffee6d',.87);
      at(0,17,.8+.11*fire,.13*sin(t*7.61+angle));
      path('M-3 2Q-5 -2 0 -12Q6 -4 2 2Z','#fffdd1');c.restore();
      line(-8,19,5,20,'#ffde59',.66);c.restore();
    }
    function distance(){
      const n=tall?19:34;
      for(let j=0;j<n;j++){
        const z=wave(j*.61843+t*(.011+.003*cos(84*j))),f=.19+.64*wave(j*.278611+.382);
        let x=f*W+sin(j*3.4+t*.36)*19*s,y=(1-z)*(tall?413:361)-25;
        let u=x/W;
        if(tall&&y<214&&u<.553)continue;
        let maxY=130+204*min(1,abs(u-V/W)*6.36);
        if(tall)maxY+=154;
        const A=clamp(ease(-11,51,y)*ease(maxY,maxY-63,y)*(u<.328?.32:.77));
        if(A<.05)continue;
        c.save();c.globalAlpha*=A;
        skyLamp(x,y,(1.54+5.7*pow(wave(j*.3714),3))*s,.122*sin(j*1.74+t*.71),j,.42+.36*cos(j+t*3.71));c.restore()
      }
    }
    function rockets(energy){
      const cx=tall?.713*W:.677*W,cy=tall?231:159;
      for(let j=0;j<3;j++){
        const x=cx+(j===1?-.264*W:j===2?.062*W:0),y=cy+(j===1?45:j===2?43:0);
        let u=wave(t/(12.4+j*.52)+[.136,.099,.746][j]);
        if(u>.381||u<.012)continue;
        const f=(u-.012)/.369,R=s*(j===0?88:57)*(1+.12*energy),A=ease(0,.054,f)*ease(1,.165,f);
        const C=j===1?'#f38c54':j===2?'#ffa782':'#ffbf6d';
        c.save();
        c.globalAlpha*=clamp(A*(j===0?.928:.61));
        glow(x,y,R*1.45,R*1.31,C,.21*(1-f));
        for(let i=0;i<98;i++){
          const a=i*2.39996+.018*cos(i*9.76),len=R*(.38+.65*wave(i*13.391+j*6.1));
          const k=1-pow(1-f,2.1),z=1-pow(1-max(0,f-.1*wave(i*.42)),2.1);
          const D=cos(a)*len,E=sin(a)*len;
          const X=x+D*k,Y=y+E*k+R*.54*f*f;
          if(!tall&&Y>132&&abs(X-V)<163*s)continue;
          line(x+D*z,y+E*z+R*.51*f*f,X,Y,C+'9c',s*.76);
          oval(X,Y,s*(.64+.69*abs(sin(i+t*4.1))),s*.96,i%4?C:'#fff0a6');
          if(i%5===0)glow(X,Y,s*5.14,s*4.33,C,.52)
        }
        c.restore()
      }
    }
    function dust(){
      for(let j=0;j<(tall?42:112);j++){
        const v=wave(.61342*j+t*(.027+.009*sin(j)));
        const x=W*wave(j*.37326)+s*32*sin(j+t*.51)+14*drift;
        const y=674-v*366+36*cos(j+1.93*v);
        const a=pow(.5+.5*cos(t*(1.27+wave(j*.831))+j),2)*sin(v*PI);
        if(a<.08)continue;
        const r=s*(.44+.99*wave(8.392*j));
        c.save();c.globalAlpha*=a;
        oval(x,y,r,r*.83,'#ffe197',.33);glow(x,y,5*r,5*r,'#ffa637',.39);c.restore()
      }
    }
    // Bamboo carp. Individually painted scales are cached. The tail lobes,
    // pelvic fins, silk streamers and whiskers keep their own turning points.
    function scales(){
      return sprite('golden-fish',-76,-54,177,115,2.6,()=>{
        const d='M-69 -7C-51 -9 -42 -35 -8 -44Q20 -52 48 -38Q64 -30 80 -11L87 -10L91 -6L87 -3L79 -2L89 1L88 5L77 6C66 33 34 43 9 42C-28 40 -40 18 -65 10L-72 9Z';
        const skin=grad(-45,41,'#bb130d','#ee3911','#ff8923','#ffd344','#fff29a','#ff9021');
        path(d,skin);c.save();c.clip(new Path2D(d));
        glow(14,10,73,48,'#ffdb52',.64);
        path('M-75 -6L-34 -38L6 -48L48 -39L66 -19Q19 -32 -14 -22T-71 1Z','#a61c1151');
        for(let j=-47;j<42;j+=13){
          const L=[];
          for(let v=-41;v<44;v+=5){
            const x=j-.43*(1-(v/44)**2)*(j-12);
            L.push([x,v])
          }
          poly(L,'#fa4f1d57',1.21)
        }
        for(let col=0;col<10;col++){
          const X=36-col*11.35;
          for(let row=-5;row<=5;row++){
            const v=row*11.26+(col%2?5.51:0);
            const x=X+3.21*sin(row*.617)-pow(v/38,2)*6.2;
            if(v>28||v<-41)continue;
            at(x,v,.77+.215*ease(-51,12,X),.048*row);
            const C=v<-17?'#fca125':v<6?'#ffd23c':'#fff198';
            path('M0 -6.58C-12 -7 -14.6 4 -2.5 7Q4.4 2.2 1 -6Z',v<1?'#c916132d':'#ffde661f');
            path('M0 -6.4C-11.7 -6.2 -14.2 4.37 -2.36 7.5','#af1a16a6',2.93);
            path('M0 -6.1C-11.8 -5.76 -13.8 4.19 -2.36 7.13',C,1.61);
            path('M-1 -3.52Q-9 -1 -4 2.8',C+'ce',1.05);
            if((col+row)%3===0)oval(-1,2,.95,1.37,'#fff7af');
            c.restore()
          }
        }
        path('M46 -39Q57 -21 39 -8Q25 5 33 22Q36 30 53 33Q75 35 93 13L96 -28Z',grad(-39,33,'#ae100f','#ec340f','#ff7722','#ffd953','#fff5a3'));
        path('M48 -37Q60 -21 43 -7Q31 4 34 16Q40 33 57 28Q45 23 45 11Q45 5 49 4Q47 11 53 15Q57 8 69 14Q78 15 82 -1L95 -5L75 -29Z','#df321342');
        path('M45 -37Q55 -21 39 -9Q25 2 31 20Q35 30 54 31','#a51d15',3.44);
        path('M45 -38Q54 -21 38 -9Q24 2 30 20Q34 31 54 32','#ffcc4e',1.48);
        path('M49 21Q38 13 46 7Q52 3 54 8Q53 14 49 10M63 15Q58 22 49 20M53 25Q62 27 67 19','#b32b11',1.93);
        path('M49 21Q37 12 46 7Q52 3 54 8M64 16Q59 24 51 23','#fff190',1.12);
        path('M-41 20Q8 42 39 27Q54 35 68 29L36 48L4 47L-25 36Z','#fff7be89');
        flecks(-71,-47,170,96,5262,'#7f2011',.36);flecks(-71,-47,170,96,3927,'#ffe573',.47);
        c.restore();
        path(d,'#96211a',2.69);
        path(d,'#ffb630',1.37);
        path('M-67 -6Q-46 -13 -36 -25Q-13 -44 12 -44Q31 -44 51 -35','#ffe87a',1.55);
        path('M43 -24Q50 -33 61 -29L70 -20Q60 -22 50 -17Z','#b52616');
        path('M45 -25Q56 -35 69 -20','#ffdf5b',1.71);
        oval(56,-13,12.71,12.36,'#862013');oval(56,-13,11.36,10.72,'#ffe06a');
        oval(56,-13,9.02,9.02,'#fff4b4');oval(57.71,-13.16,7.38,7.67,'#381725');
        oval(58,-13.64,5.5,5.16,'#1d182a');
        oval(61,-16,2.35,2.17,'#fffedc');oval(56,-10.1,1.11,1.23,'#ef7830');
        oval(76,-10,.97,1.23,'#751e1a');
        path('M76 -4Q78 -10 87 -10Q92 -9 91 -6Q90 -2 80 -1L89 1Q91 4 86 6L78 5L72 1','#a52214',3.4);
        path('M78 -6Q85 -11 90 -7M80 3Q85 6 88 3','#ffb838',1.26);
      })
    }
    function lobe(color,amplitude,offset,shorter){
      const p=offset,l=shorter?.851:1;
      const ray=(u,v)=>{
        const a=v*PI;
        const z=u*u;
        const a1=4.6*u-p*.84;
        const w=sin(a1)*amplitude;
        const b=4.5*sin(4*u-1.4*p)+12*sin(p-4.4*u);
        const X=-l*u*(69+6.8*sin(a)+5.3*cos(a*2.8)+4*v)+1.8*w*z;
        const Y=-(19+8*u)*u+(.5-v)*(12*u+39*z)+b*z*.64-8.1*v*sin(3.15*u);
        return [X,Y]
      };
      for(let j=0;j<12;j++){
        const a=[],b=[];
        for(let i=0;i<=14;i++){
          a.push(ray(i/14,j/12));b.push(ray(i/14,(j+1)/12))
        }
        const id=j%3;
        poly(a.concat(b.reverse()),[color,'#f24a12','#cc2511'][id]);
        poly(a,j%2?'#ff9225':'#ffba3b',1.52);
        if(!j||j===11)poly(j?b:a,'#ffe687',1.49);
        line(a[14][0],a[14][1],b[0][0],b[0][1],'#ffab2b',1.44)
      }
      glow(-32,-12,52,37,'#ffb52c',.36)
    }
    function dorsal(){
      path('M-42 -18Q-50 -35 -61 -48L-42 -46L-47 -51L-31 -50L-34 -57L-21 -54L-19 -62L-8 -59L-5 -66L7 -61L15 -66L22 -58L26 -58L37 -34Z',grad(-66,-17,'#bd160f','#ea3414','#ff8622'));
      for(let j=0;j<9;j++){
        const x=-55+9.7*j,y=-48-10*sin(j*.25)-3.61*sin(j*.43);
        poly([[x,y],[x+8,-38],[x+20,-27]],j%2?'#f88a1c':'#ffc344',1.09)
      }
      path('M-61 -48L-42 -46L-47 -51L-31 -50L-34 -57L-21 -54L-19 -62L-8 -59L-5 -66L7 -61L15 -66L22 -58L26 -58L37 -34','#ffba39',1.11)
    }
    function fin(x,y,k,q){
      at(x,y,k,.184*sin(q)-.16);
      const d='M0 0Q-9 -6 -18 -2Q-34 6 -62 -5L-52 5Q-67 10 -71 5Q-58 18 -46 14Q-56 21 -66 19Q-50 29 -35 19Q-19 16 -7 10Z';
      path(d,grad(-5,21,'#ffc12e','#fb4d14','#bf1710','#f86518'));path(d,'#ffbc26',1.29);
      path('M-2 1Q-18 10 -55 1M-4 3Q-18 15 -57 11M-4 7Q-21 15 -48 20','#ffb534',1.41);
      path('M-1 1Q-9 -6 -18 -2Q-34 6 -62 -5','#ffe673',.98);c.restore()
    }
    function carp(x,y,k,angle,note){
      const q=t*2.52+.53*sin(t*.94)+note*.76;
      glow(x,y,183*k,142*k,'#f03110',.49+note*.19);
      glow(x,y,133*k,97*k,'#ff751a',.48+note*.21);
      at(x,y,k,angle);
      at(-59,1,.995,.05+.081*sin(q+.45));
      lobe('#e42f13',.96,q,false);
      c.scale(1.045,-.921);c.rotate(-.13+.127*sin(q-.25));
      lobe('#ab1e12',.84,q+.42,true);c.restore();
      at(0,-27,1,.041*sin(q));c.translate(0,27);dorsal();c.restore();
      fin(-4,34,.596,q);fin(43,22,.493,q-.633);
      stamp(scales());
      fin(23,12,.843,q-1.4);
      for(let j=0;j<2;j++){
        at(80,1,j?.862:1.018,.088*sin(q+j*.83)+.23*j);
        path('M-2 1Q25 -1 26 14C27 23 10 29 9 18Q11 11 16 17','#a92613',2.6);
        path('M-2 1Q25 -1 26 14C27 23 10 29 9 18Q11 11 16 17','#ffbe35',1.1);
        c.restore()
      }
      trim(48,32,.71,q*.8,'#d32613');trim(-36,27,.594,q*.91,'#c62318');
      glow(0,9,66,48,'#fff06b',.217+note*.35);glow(56,-13,27,22,'#ffdc42',.071+note*.136);
      c.restore()
    }
    function ribbon(x,y,len,w,q,C,B){
      const L=[],R=[],M=[];
      for(let i=0;i<=20;i++){
        const v=i/20,a=x-v*(23+wind*13)+sin(5.7*v-q)*v*18,b=y+v*len+4*v*sin(q+v);
        const h=w*(.48+.38*sin(v*8+q));
        L.push([a-h,b]);R.push([a+h,b+sin(v*3.11)*2]);M.push([a+h*.66,b])
      }
      poly(L.concat(R.reverse()),C);poly(L,B,.73);poly(M,B,.69)
    }
    function blossom(x,y,r){
      for(let j=0;j<6;j++){
        const a=j*PI/3;
        oval(x+cos(a)*.51*r,y+sin(a)*.51*r,.56*r,.37*r,j%2?'#eb4820':'#ff9633',a)
      }
      oval(x,y,.38*r,.39*r,'#ffec93')
    }
    function hair(){
      return sprite('hair',-42,-62,83,85,2.3,()=>{
        // Profile in reflected firelight. A double chignon with flower pins.
        path('M-12 7Q-20 -9 -8 -20Q2 -27 10 -18Q13 -15 13 -10L16 -6L14 -4.5L14 -2L13.5 2L10 4L5 4L4 12L-2 17L-15 10Z',grad(-22,13,'#ffb050','#ffbe6d','#dd773b','#975031'));
        path('M6 4L10 4L6 6L4 11L2 10Z','#b15a36');
        path('M11 -13L13 -11L16 -6L14 -5L13 -7L10 -8Z','#ffe78b');
        path('M6 -9L9 -8L12 -9M6 -13Q10 -15 12 -11','#481d24',.91);
        line(11.78,-2.61,14,-2.91,'#bf2a1c',1.15);
        path('M-21 1Q-33 -8 -25 -17Q-22 -24 -18 -25Q-29 -35 -22 -44Q-11 -56 -2 -43Q10 -50 12 -35Q24 -26 9 -19Q2 -15 -3 -6L-6 -2L-5 7Q-12 9 -21 1Z','#151221');
        path('M-26 -16Q-18 -27 3 -21Q17 -24 11 -36Q20 -26 11 -22Q4 -15 -1 -11Q-18 -7 -25 -4L-17 -13Z','#21152a');
        path('M-4 -23Q-19 -28 -20 -37Q-19 -46 -11 -45Q-4 -44 -3 -37Q0 -28 -4 -23Z','#2c1b2a');
        path('M-17 -25Q-31 -40 -12 -48Q-2 -49 -1 -42Q14 -50 13 -33Q24 -24 11 -20','#ffae4c',1.12);
        path('M-21 -4Q-28 -15 -12 -20M-18 -34Q-18 -44 -10 -42M-14 1Q-16 -10 1 -19M-1 -40Q10 -47 10 -33','#734037',.97);
        path('M5 -42Q10 -40 9 -35M12 -31Q16 -28 11 -25M-18 -46Q-23 -42 -24 -35','#b87a45',.81);
        path('M-7 -7Q-2 -13 .21 -7Q.83 -3 -5 -1Z','#d37845');
        line(-30,-32,7,-23,'#ffc751',2.02);line(-30,-35,12,-27,'#cb743c',.94);
        line(-6,-27,7,-43,'#ffb547',1.17);
        oval(-30,-32,2.7,2.3,'#ffe58b');oval(7,-43,2.43,2.41,'#fddb75');
        blossom(-19,-27,8.7);blossom(-11,-25,4.91);blossom(5,-26,5.64);blossom(-22,-34,5.4);
        for(let j=0;j<8;j++)oval(-23+j*3.32,-19+2*sin(j*.55),1.05,1.19,amber);
      })
    }
    function silkRobe(){
      return sprite('silk-robe',-59,-151,126,163,2.15,()=>{
        path('M-24 -14L-2 -19L24 -9L34 -6L38 -2L19 -1L1 -4L-12 1L-27 1Z','#201323');
        const hem='M-16 -106L13 -110C19 -93 19 -72 25 -48Q29 -22 36 -8Q20 -3 8 -6L-3 -3Q-23 -7 -43 -5Q-31 -24 -29 -45Q-24 -69 -23 -82Z';
        path(hem,grad(-110,0,'#411828','#831c22','#982421','#50172c','#350e25'));c.save();c.clip(new Path2D(hem));
        for(let i=-4;i<=5;i++){
          const a=i*3.57,b=i*7.17;
          poly([[a,-99],[a*1.61,-43],[b+2,-3],[b-4,-4],[a*1.43,-49]],i%2?'#c8402564':'#2c183180');
          poly([[a,-91],[a*1.5,-48],[b,-6]],'#ee8b3249',1.01)
        }
        path('M16 -103Q11 -69 23 -5L43 -3L28 -97Z','#c53a28');
        path('M16 -90Q18 -43 28 -13M-41 -12Q-23 -15 -7 -11Q9 -8 36 -15','#f29841',1.26);
        path('M-41 -9Q-23 -13 -7 -8Q9 -6 36 -12','#ad6039',2.91);
        for(let j=0;j<32;j++){
          let x=29*cos(j*7.163),y=-73+54*wave(j*.279);
          if(j%3===0)blossom(x,y,1.53);else oval(x,y,.74,.79,'#f9914e')
        }
        flecks(-40,-110,82,110,1521,'#ff9f61',.25);c.restore();
        path('M-35 -31C-26 -72 -39 -104 -25 -126L-10 -138L6 -141L20 -133L28 -117L16 -95Q7 -91 1 -97Q-7 -78 -11 -53Q-16 -34 -35 -31Z','#791829');
        path('M-30 -38Q-16 -68 -21 -94L-28 -116L-19 -135L-3 -141L12 -137L23 -128L16 -102L10 -97L4 -102L-8 -93L-3 -72L-11 -56L-16 -44Z',grad(-143,-48,'#d14120','#a72020','#5e1426'));
        path('M-10 -139Q-6 -145 4 -143L15 -139L20 -131L14 -129L5 -134L-2 -133Z','#ffc765');
        path('M8 -136L14 -129L5 -116L-8 -107L-6 -124Z','#8e151b');
        path('M-26 -106Q-1 -99 15 -106L16 -97Q4 -92 -24 -95Z','#15525a');
        path('M-24 -104L-6 -102L14 -104M-23 -96L-6 -94L14 -97','#ffc462',1.44);
        path('M-17 -99L-35 -107Q-43 -103 -39 -94L-31 -88L-23 -91L-20 -98L-7 -89L0 -92L-2 -102Z','#1c6467');
        path('M-37 -103L-27 -101L-19 -96L-25 -93L-33 -95M-19 -97L-8 -94','#eeab51',1.27);
        path('M-16 -139Q-38 -133 -36 -101Q-38 -64 -24 -49L-12 -57Q-24 -67 -23 -92Q-26 -124 -9 -132Z','#ae2921');
        path('M-15 -137Q-35 -132 -33 -105Q-35 -74 -24 -54','#fc9a43',1.37);
        path('M-14 -136Q-33 -130 -31 -104Q-32 -74 -22 -56','#e17025',1.12);
        for(let j=0;j<6;j++)blossom(-27+sin(j*.76)*2,-111+j*8.3,2.22)
      })
    }
    function bearer(x,y,scale,note){
      const breath=sin(t*1.82),beat=sin(t*1.26+.46);
      const arm=breath*1.73-note*5.21;
      const pole=.215+.042*beat+.033*drift+.057*note;
      const length=tall?211:186;
      const handX=42+.75*arm,handY=-111+arm;
      const fx=handX+sin(pole)*length,fy=handY-length*cos(pole);
      at(x,y,scale);
      glow(8,12,101,16,'#150e23',.82);oval(-4,.7,44,5.31,'#1e122298');
      glow(fx,3,76,30,'#e96229',.36+.18*note);
      ribbon(-13,-131,115,10,t*1.33,'#821323','#d37a38');
      stamp(silkRobe());
      ribbon(-16,-97,76,5.4,t*1.37+.22,'#12525e','#daab55');
      ribbon(-19,-97,82,4.1,t*1.38+.72,'#227076','#ffaf4b');
      at(1,-151,1,-.171+breath*.027-.093*note);
      stamp(hair());
      for(let j=0;j<3;j++){
        const u=-24+j*3.57,v=-9+5*j;
        line(u,-24,u+2.31*beat,v,'#efa553',.61);
        oval(u+2.31*beat,v,1.13,1.61,'#ffdf72')
      }
      line(-3,-2,-4+beat,8,amber,.71);oval(-4+beat,8,1.64,2.03,'#f9db76');
      c.restore();
      glow(7,-151,38,48,'#f48627',.17+.091*note);
      at(handX,handY,1,pole);
      line(0,31,0,-length,'#45211e',4.17);
      line(-.72,29,-.72,-length,'#f6b448',1.27);
      for(let i=0;i<5;i++){
        const y=-i*33+7;
        line(-2.31,y,2.39,y,'#7c241b',1.97);line(-2.21,y-.98,2.27,y-.98,'#ffd379',.72)
      }
      c.restore();
      at(3,-122,1,.037*breath+.021*arm);
      path('M-16 -8Q0 -15 13 -10Q23 -4 24 5L36 6L39 18Q37 41 19 62Q9 66 3 52Q7 36 -4 26Q-17 10 -16 -8Z','#841925');
      path('M-12 -6Q-1 -13 10 -6Q19 -4 24 8L32 8L37 16Q38 34 22 54L25 38L19 41L15 61Q6 59 8 48Q7 27 -5 15Z',grad(-12,49,'#f25721','#b82620','#921c23','#581428'));
      path('M-9 -4Q8 -12 20 8L28 12L23 34L19 24L8 21Z','#d83720');
      path('M-11 -7Q5 -14 13 -7L21 4L28 7M7 17L18 27L18 37','#f69943',1.46);
      path('M23 7L32 3L38 11L35 27L29 24L29 16Z','#ffb751');
      path('M26 5L33 4L37 10L33 17L29 11Z','#822222');
      for(let j=0;j<4;j++)blossom(11+sin(j)*4,j*7.16,1.92);
      c.restore();
      at(handX,handY,1,pole);
      path('M-8 -4L-4 -8L1 -8L2 -5L4 -6L5 1Q1 4 -5 2L-7 5Z','#e6904e');
      path('M-4 -7L1 -8L3 -4M0 -4L4 -4M1 -1L4 -1',gold,.94);c.restore();
      carp(fx,fy,tall?.874:.963,-.139+.082*sin(t*1.53+.61)+.079*note,note);
      c.restore()
    }
    function child(x,y,z,note){
      // A little companion follows the paper carp with a rabbit on a reed.
      const lift=.74*sin(t*1.72)+.36*cos(t*3.51)-3.7*note;
      at(x,y,z);
      glow(-3,4,48,9,'#1a0e20',.86);glow(58,0,42,12,'#ef6322',.33+.13*note);oval(-2,.41,21,2.91,'#1e1123b5');
      path('M-13 -34L-19 -6L-25 -4Q-27 -1 -20 0L-12 0L-2 -26L6 -18L10 -1L21 0L24 -1L23 -3L17 -5L12 -31Z','#1a1123');
      path('M-20 -1L-12 -.4M12 -1L22 -.6','#b06f40',1.26);
      at(-1,-52+lift*.29,1,.067*cos(t*1.43));
      path('M-13 -9Q-20 -23 -26 -24L-34 -32L-40 -26L-28 -10L-18 2Z','#165665');
      path('M-37 -26L-33 -30L-23 -19L-19 -18L-15 -8L-27 -14Z','#318182');
      path('M-13 -9Q-17 -22 -24 -22L-32 -32','#ffd263',1.71);
      path('M-34 -29L-38 -28L-46 -39L-43 -39L-40 -35L-39 -38L-35 -35Z','#ffac57');
      path('M-36 -33L-32 -30L-38 -25L-41 -27Z','#ed7331');
      path('M-18 -11L-5 -20Q4 -20 14 -14Q18 -7 15 6L25 35L18 38L4 31L-8 36L-20 31L-15 11Z','#173a51');
      path('M-15 -9L-4 -16L11 -13L9 -4L8 11L16 29L6 27L-8 32L-17 27L-9 11Z','#136b72');
      path('M-14 -8L-6 -16L6 -17L14 -11L3 -10L-4 -5Z','#ec5322');
      path('M-12 -9L-5 -14L9 -14M-17 28L-9 31L7 26L15 30','#ffc35c',1.51);
      path('M-15 8L15 6L16 11L-14 14Z','#95301e');
      path('M11 7L13 11L20 29M-11 11L7 10','#f0a341',1.35);
      for(let j=0;j<5;j++)blossom(-11+j*4.71,23-3.2*sin(j*1.56),1.32);
      at(-6,-24,1.12,.35+.039*lift);
      path('M-12 -8Q-8 -18 1 -14Q13 -11 10 2L4 11L-3 12L-11 8L-12 2L-15 -.5L-13 -2Z','#ee9046');
      path('M-14 0L-12 -3Q-11 -10 -4 -10L1 -4Q-8 -4 -7 4L-12 1Z','#ffcf72');
      path('M-11 -7Q-11 -14 -2 -16Q7 -18 12 -8Q15 -2 9 6L3 10L-1 8L-2 2L-6 -6Z','#251220');
      path('M-12 -9Q-4 -18 7 -12L12 -6','#ffaf43',1.21);
      oval(8,-14,5.81,5.43,ink);oval(-8,-14,4.13,4.02,ink);
      line(5,-10,12,-13,'#e02e13',2.63);
      oval(-10.1,-3.2,1.17,1.45,'#421922');line(-11,4,-8,5,'#89301b',.9);
      oval(1,2,2.71,3.53,'#f9a459');c.restore();
      path('M10 -11Q19 -9 19 -2L23 2L31 -2L37 8L17 19L11 12L14 4L9 -1Z','#17656c');
      path('M11 -8L18 -4L23 4L33 1L36 7L17 15L16 9L18 4Z','#1d4257');
      path('M28 -1L34 -3L38 5L34 9Z','#df6624');
      line(33,-.8,39,-4,'#f6ad58',3.61);
      at(39,-4,1,.087*sin(t*1.62+.3));
      line(-4,5,26,-15,'#632220',1.92);line(3,-1,25,-15,'#ffc240',.71);
      line(24,-14,26,-2,'#f49a36',.91);
      glow(26,6,38,33,'#ff7622',.57+.28*note);
      // A translucent rabbit lantern.
      oval(23,3,11,8.1,'#ffb52d');oval(35,2,4.73,4.34,'#fff487');
      oval(14,-3.51,7.31,7.29,'#ffdb59');oval(13,-13,2.63,8.31,'#ffdc62',.22);
      oval(18,-12,2.64,8.62,'#ffca4c',.54);oval(13,-13,1.1,5.47,'#e66a25',.22);
      oval(16,4,6.8,6.59,'#fff19d');oval(25,5,7.73,6.4,'#ffed84');
      oval(10.9,-5.3,1.29,1.41,'#972116');
      path('M9 1Q14 2 19 -4L21 -2Q17 4 10 4Z','#d53117');
      oval(15,4,1.6,1.6,'#ffc53b');
      line(23,11,23,22,'#fa5d16',2.19);
      c.restore();c.restore();c.restore()
    }
    function walkers(){
      // Guests cross behind the family in two lanes. A body turns slightly as
      // its feet change support. Each handheld lantern lags behind its wrist.
      const N=tall?2:4;
      for(let j=0;j<N;j++){
        const lady=j%2===0,d=lady?1:-1;
        const offset=tall?[.276,.256]:W===1140?[.341,.305,.89,.914]:[.44,.318,.87,.944];
        const u=wave(offset[j]+t*(tall?.028:.0141)*(1+j*.067));
        const x=W*(d===1?u:1-u);
        const v=(x-V)/W;
        const room=tall?.33:W===1140?.242:v<0?.167:.191;
        const A=.962*ease(room,room-(tall?.081:.043),abs(v));
        if(A<.012)continue;
        const cycle=t*(2.74+j*.117)+j*3.04;
        const y=628+j*4+sin(j*.76)*10,k=(1.16+j*.064)*s;
        at(x,y,k);c.scale(d,1);c.globalAlpha*=A*.944;
        oval(0,1,24,3.26,'#120b1f8c');
        for(let z=0;z<2;z++){
          const q=cycle+z*PI,x=12*sin(q),y=-5*max(0,cos(q));
          poly([[-5,-23],[x-4,y-4],[x-4,y],[x+6,y],[x+6,y-1],[x+2,y-4],[6,-25]],ink)
        }
        at(0,1.51*sin(cycle*2+.36));
        const coat=['#782937','#1a354b','#7e4431','#462438'][j];
        path('M-11 -75L-17 -60L-10 -42L-17 -16L-15 -6L-3 -8L3 -6L15 -10L13 -26L9 -49L16 -57Q15 -74 4 -78L-4 -80Z',coat);
        path('M-11 -69L-16 -59L-11 -47L-9 -28L-14 -10L-5 -14L-2 -41L6 -59Z','#22192e99');
        path('M3 -78L14 -68L11 -61L9 -69Z','#dc7f3e');
        path('M-7 -57L-5 -27L-9 -16M1 -51L3 -34L2 -11M8 -45L10 -18','#cf622a59',1.03);
        path('M-12 -51L10 -54L11 -49L-10 -47Z','#a84a2b');
        path('M-12 -13L-4 -12L4 -14L13 -13M-7 -74L9 -67','#cb803d',1.17);
        path('M-8 -95Q-1 -100 5 -94L8 -88L10 -85L7 -84L5 -80L-5 -76L-8 -84Z','#bf7546');
        path('M-9 -82Q-15 -96 -3 -97Q4 -99 7 -91L0 -90L-2 -83L-6 -77Z',ink);
        if(lady){
          oval(-7,-96,6.1,6.4,ink);line(-13,-93,1,-94,'#ffab4a',1.17);oval(-10,-92,2.2,2.3,red);
          path('M-6 -76Q-24 -65 -17 -44Q-14 -34 -21 -21L-17 -23Q-10 -35 -15 -48Q-16 -68 -2 -74Z','#aa4b35')
        }else{
          path('M-9 -88L-8 -101L3 -100L8 -90Z','#161729');line(-16,-93,10,-92,ink,1.59)
        }
        line(4,-87,6,-87.3,ink,.92);
        path('M9 -84L6 -82L5 -80L0 -80L4 -78L7 -80L9 -81Z','#7b2925');
        at(4,-64,1,.28*sin(cycle));
        path('M-7 -6L0 -10L6 -6L10 5L26 4L26 12L9 19L0 12Z',coat);
        line(23,6,29,6,'#e4a054',2.63);
        line(26,9,39,-1,'#85502f',1.11);
        at(39,-1,1,-.39*sin(cycle-.55));line(0,0,0,12,ink,.83);
        lantern(0,15,7.53,j%3,j,.13,0);c.restore();
        c.restore();c.restore();c.restore()
      }
    }
    function wishes(dt,still){
      for(let j=releases.length-1;j>=0;j--){
        const r=releases[j];r.age+=dt;
        const elapsed=still?.24:r.age,v=elapsed;
        const startX=(r.x*w-dx)/sx,startY=(r.y*h-dy)/sy;
        const Y=startY-v*(64+8*r.velocity)-9*sqrt(v)+ease(89,15,startY)*41*ease(0,.41,v);
        const X=startX+(sin(.96*v+r.phase)-sin(r.phase))*17*s+v*(3+5*sin(r.phase))*s;
        const R=s*(17+8*r.velocity)*(.56+.44*ease(0,.38,v))*max(.31,1-.047*v);
        if((still&&r.age>.58)||v>14||Y< -42){releases.splice(j,1);continue}
        c.save();c.globalAlpha*=ease(-28,46,Y)*ease(14,10,v);
        for(let z=0;z<12;z++){
          const u=wave(v*.74+z*.128);
          const a=sin(z*31.2+v*.8)*R*u*1.23;
          const b=Y+R+u*min(90,(v+.09)*83);
          oval(X+a,b,.81+.94*(1-u),1.1*(1-u)+.33,'#ffd157b3')
        }
        skyLamp(X,Y,R,.128*sin(r.phase+v*1.79),r.index,.62+.34*sin(v*4.3));
        c.restore();
        glow(startX,startY,s*42,s*43,'#ff9b32',ease(.64,.01,v)*.55)
      }
    }
    return {
      resize,
      press({x,y,index,velocity}){
        if(releases.length>=12)releases.shift();
        releases.push({x,y,index,velocity,age:0,phase:index*1.92+sin(3*t)});
        for(let a of lamps){
          const d=hypot(x-(dx+sx*a.x)/w,y-(dy+sy*(a.y+a.drop))/h);
          a.kick=clamp(a.kick+velocity*(ease(.47,0,d)+(a.index===index?.7:0)))
        }
      },
      draw({time,dt,still,energy,notes,pointer}){
        t=still?0:time;bright=energy;
        drift=still?0:sin(t*.41)*.46+(pointer.active?pointer.x-.5:0);
        wind=still?0:sin(t*1.03)*.34+energy*.6;
        c.save();c.translate(dx,dy);c.scale(sx,sy);
        c.lineJoin='round';c.lineCap='round';
        c.drawImage(stock,0,0,W,1000);
        c.imageSmoothingQuality='medium';
        rockets(energy);distance();awnings(notes,pointer);
        for(let a of lamps)a.kick*=Math.exp(-dt*1.92);
        const x=V+(tall?-.058:.004)*W,y=tall?677:701;
        const accent=clamp(.33*energy+.65*notes[2]+.31*notes[4]);
        for(let j=0;j<7;j++){
          const f=j/6,q=t*1.26+j*2.08;
          glow(V+(f-.5)*.572*W,539+17*sin(q*.46),91*s,53*s,'#ff8b2a',.09+.045*sin(q))
        }
        walkers();
        bearer(x,y,s,accent);
        child(x+119*s,y+4,s*1.086,accent);
        dust();wishes(dt,still);
        c.restore()
      },
      destroy(){lamps=[];garlands=[];releases=[];sprites.clear();paths.clear();stock=null}
    }
  };
  window.GuoyueScenes[key].assets=ratio=>[source(sizeFor(ratio))];
})();
