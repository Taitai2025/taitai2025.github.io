/* 大漠驼铃 · 中阮
 * A procession on the crest of a dune. The hand-painted backdrop and the
 * walkers share two cubic profiles, the trail and its occluding foreground.
 */
(() => {
  'use strict';
  const key = 'dunes';
  const sizeFor = r => r < .755 ? 560 : r < 1.413 ? 1140 : r < 2.091 ? 1800 : 2440;
  const source = W => 'dunes-' + W + '.webp';
  const trail = [[0,701],[.16,642],[.301,614],[.433,582],[.522,580],[.66,547],[.72,538],[.806,551],[.89,596],[1,612]];
  const ridge = [[0,458],[.093,491],[.133,534],[.178,596],[.265,676],[.322,672],[.407,652],[.537,694],[.613,737],[.752,682],[.813,617],[.873,532],[.952,488],[1,507]];
  const {PI,cos,sin,min,max,abs,pow,floor,sqrt,atan2} = Math;
  const clamp = (v,low=0,high=1) => max(low,min(high,v));
  const tau = 2*PI;
  const wave = u => u-floor(u);
  const smooth = t => t*t*(3-2*t);
  const ease = (a,b,t) => smooth(clamp((t-a)/(b-a)));
  function spline(L,x,T=1){
    let i=0;
    while(i<L.length-2 && x>L[i+1][0]) i++;
    const [a,b]=L[i], [p,q]=L[i+1], [u,v]=i?L[i-1]:[2*a-p,2*b-q], [r,s]=L[i+2]||[2*p-a,2*q-b];
    const d=p-a,t=clamp((x-a)/d);
    return b+(q-b)*smooth(t)+T*d*(t*(1-t))*((1-t)*(q-v)/(p-u)-t*(s-b)/(r-a));
  }
  const silk = [
    ['#c12720','#761e2a','#ffad54'], ['#15777c','#123949','#a5d6b7'],
    ['#f5b535','#9b461f','#fff2ab'], ['#a92d3d','#551e3a','#ffa56d'],
    ['#315990','#122a54','#e9c16c']
  ];
  const coats = [
    ['#38222a','#221d29','#794030','#cf8750'],
    ['#3a2c31','#201e2b','#674230','#e2a05d'],
    ['#573032','#30212e','#81432a','#e59950'],
    ['#472833','#251d2c','#744340','#cf8651']
  ];
  const roles = [
    ['guide',0],['rider',121],['pack',281],['pack',438],['rider',613],['guide',732],
    ['pack',852],['rider',1009],['pack',1177],['guide',1305],['rider',1433],['pack',1605],['pack',1754]
  ];
  const span=1918;
  (window.GuoyueScenes ||= {})[key] = ({ctx:c,asset}) => {
    let W,w,h,sx,sy,dx,dy,base,clip,image,tall,pace,travel=0,wind=0,t=0;
    const ribbons=[];
    const cache=new Map();
    const path=(d,C,width=0)=>{
      let p=cache.get(d);
      if(!p){p=new Path2D(d);cache.set(d,p)}
      if(width){c.lineWidth=width;c.strokeStyle=C;c.stroke(p)}
      else {c.fillStyle=C;c.fill(p)}
    };
    function poly(L,C,width=0){
      c.beginPath();c.moveTo(L[0][0],L[0][1]);
      for(let i=1;i<L.length;i++)c.lineTo(L[i][0],L[i][1]);
      if(width){c.lineWidth=width;c.strokeStyle=C;c.stroke()}
      else{c.fillStyle=C;c.fill()}
    }
    function line(x,y,u,v,C,width=1){
      c.beginPath();c.moveTo(x,y);c.lineTo(u,v);c.lineWidth=width;c.strokeStyle=C;c.stroke()
    }
    function oval(x,y,a,b,C,R=0){
      c.beginPath();c.ellipse(x,y,a,b,R,0,tau);c.fillStyle=C;c.fill()
    }
    function begin(x,y,s=1,R=0){
      c.save();c.translate(x,y);
      if(R)c.rotate(R);
      if(s!==1)c.scale(s,s);
    }
    function glow(x,y,a,b,C,A){
      if(A<=.008)return;
      begin(x,y);c.scale(a,b);c.globalAlpha*=clamp(A);
      const g=c.createRadialGradient(0,0,0,0,0,1);
      g.addColorStop(0,C);g.addColorStop(.43,C+'79');g.addColorStop(1,C+'00');
      c.fillStyle=g;c.fillRect(-1,-1,2,2);c.restore()
    }
    const height=x=>spline(trail,x/W,.93)+4+174*ease(.809,.915,x/W)+144*ease(.167,.014,x/W);
    function resize(width,height){
      w=width;h=height;
      W=sizeFor(w/h);image=asset(source(W));tall=W===560;
      const fit=w/h*1000/W;
      sx=max(.977,fit)*h/1000;sy=clamp(fit/1.04,1,1.264)*h/1000;
      dx=(w-W*sx)*.535;dy=(h-1000*sy)*.475;
      base=tall?.725:W===1140?.988:W===1800?1.089:1.235;
      pace=15.8;
      clip=new Path2D();clip.moveTo(-1,0);
      for(let x=0;x<W;x+=3)clip.lineTo(x,spline(ridge,x/W));
      clip.lineTo(W,spline(ridge,1));clip.lineTo(W,0);clip.closePath()
    }
    // A band of silk periodically turns over, showing the darker reverse.
    function band(points,palette,width,alpha=1){
      if(alpha<.014||width<.017)return;
      const [face,reverse,edge]=palette;
      const n=points.length;
      let A=[],B=[],front=points[0][2]>=0;
      c.save();c.globalAlpha*=clamp(alpha);
      function section(){
        if(A.length<2)return;
        poly(A.concat(B.slice().reverse()),front?face:reverse);
        poly(A,edge,max(.38,width*.069));
        if(width>3.8)poly(B,front?reverse:edge,max(.36,width*.039));
        if(width>9.5 && A.length>2){
          for(const f of [.19,.83]){
            const a=A.map(([x,y],i)=>[x+(B[i][0]-x)*f,y+(B[i][1]-y)*f]);
            poly(a,edge+'af',max(.34,width*.046))
          }
        }
      }
      for(let i=0;i<n;i++){
        const [x,y,b]=points[i],a=points[max(0,i-1)],z=points[min(n-1,i+1)];
        const u=z[0]-a[0],v=z[1]-a[1],scale=b*width*.5/(sqrt(u*u+v*v)||1);
        const p=[x+v*scale,y-u*scale],q=[x-v*scale,y+u*scale];
        if((b>=0)!==front){
          A.push([x,y]);B.push([x,y]);section();
          A=[[x,y]];B=[[x,y]];front=b>=0
        }
        A.push(p);B.push(q)
      }
      section();c.restore()
    }
    function pennant(x,y,L,B,phase,index,drop){
      const ps=[];
      for(let j=0;j<=16;j++){
        const f=j/16,q=7.4*f-phase;
        ps.push([x-f*L, y+drop*f+L*f*(.168*sin(q)+.062*cos(q*1.93-.48*phase)),(1-f*.59)*(.46+.62*sin(q-.23))])
      }
      band(ps,silk[index%5],B)
    }
    function flash(x,y,r,a){
      if(a<.011)return;
      glow(x,y,r*4.15,r*4.15,'#ffbc42',a*.86);
      c.save();c.globalAlpha*=clamp(a*1.14);
      oval(x,y,r*.74,r*.68,'#fff7c5');
      poly([[x-r*2.2,y],[x-r*.33,y-r*.31],[x,y-r*2.51],[x+r*.31,y-r*.32],[x+r*2.15,y],[x+r*.31,y+r*.28],[x,y+r*2.53],[x-r*.31,y+r*.32]],'#ffec99');
      c.restore()
    }
    // Soles stay fixed in the sand during the supporting part of each step.
    // Left and right legs alternate, fore and hind legs pace on the same side.
    function step(cycle,stride,duty){
      const f=wave(cycle),lift=clamp((f-duty)/(1-duty));
      return [stride*(duty*.5-f+smooth(lift)),sin(PI*lift)]
    }
    function leg(animal,rear,far){
      const {s,rot,x,y,cycle,bob,shade:[main,dark,warm,rim]}=animal;
      const origin=rear?-24:23,[stride,lift]=step(cycle+(far?.5:0)+(rear?-.042:0),46,.61);
      const ankle=origin+stride,cosine=cos(rot);
      const sole=clamp((height(x+ankle*s*cosine)-y)/(s*cosine)-ankle*sin(rot)/cosine,-8,8)-(far?1.3:0)-lift*9;
      const thigh=origin+(rear?3:-2),hip=-54+bob;
      const knee=origin+(rear?-4.1:1.31)+stride*.43+lift*(rear?3:7.23),v=hip+(sole-hip)*.496-lift*3.6;
      const joint=origin+stride*.063+(rear?3.6:-3.1)+lift*3.2,w=hip+(v-hip)*.52;
      const fetlock=ankle-1.47,l=sole-5.54-lift*.75;
      const C=far?dark:main;
      c.beginPath();c.moveTo(thigh-9.15,hip);
      c.quadraticCurveTo(thigh-9.35,hip+7.9,joint-5.2,w+2.23);
      c.bezierCurveTo(joint-2.86,w+7.4,knee-3.65,v-4.7,knee-3.53,v-.87);
      c.quadraticCurveTo(knee-3.71,v+1.12,knee-2.44,v+3.05);
      c.lineTo(fetlock-1.87,l-2.17);
      c.quadraticCurveTo(fetlock-2.91,l-.8,ankle-2.88,sole-2.35);
      c.quadraticCurveTo(ankle-3.3,sole+1.11,ankle+6.4,sole+.37);
      c.quadraticCurveTo(ankle+8.23,sole-1.12,ankle+4.25,sole-2.94);
      c.lineTo(fetlock+2.75,l);c.lineTo(knee+2.62,v+2.67);
      c.quadraticCurveTo(knee+3.9,v+1.17,knee+3.51,v-1.72);
      c.lineTo(joint+4.92,w+.29);
      c.quadraticCurveTo(thigh+8.56,hip+8.67,thigh+8.5,hip);
      c.fillStyle=C;c.fill();
      if(!far){
        poly([[thigh+7,hip+2],[joint+4.61,w],[knee+3.1,v-1.56],[knee+.21,v-3.03],[joint+1,w+1]],warm);
        poly([[knee+1.78,v+2],[fetlock+1.5,l],[ankle+2.38,sole-3.07]],rim,.64);
        oval(knee-.55,v,2.72,2.51,dark);
        line(ankle+3.1,sole-2.89,ankle+6.24,sole-1.34,warm,1.12)
      }
    }
    function travelerHead(id,scarf,ph,headwear){
      const dark='#241c2b';
      path('M-4 4L-6 -3Q-5 -10 2 -9Q7 -8 6 -4L8 -1L6.7 -.3L6.6 2L4.5 4.2L1.5 4L1 7L-4 7Z','#723d30');
      path('M2 -7L6 -4L8 -1L6.6 -.4L5.5 -2L4 -2Z','#e4a056');
      path('M-.4 -3.4L2 .5L6.6 1.6L5.7 5L1.5 9L-4 2L-5 -5Z',dark);
      if(headwear){
        path('M-10 -4L-6 -6L-3 -10L2 -13L6 -9L7 -5L11 -3L4 -2.4L-6 -2Z','#40202a');
        path('M-5 -7L1 -12L5 -9L7 -5L3 -6Z','#873d34');
        path('M-9 -4L2 -3.2L11 -3.1','#f1b257',.9)
      }else{
        path('M-7 -1Q-9 -4 -7.2 -8Q-6 -11 -3 -10Q4 -14 7 -8Q9 -6 7 -4L-1 -3L-4 5L-7 3Z',scarf);
        path('M-7 -7L-3 -10L3 -11L7 -7L6 -6L.7 -7.4Z','#e7994f');
        path('M-6 -3L2 -5.8L7 -5.4','#f5cb81',1.03)
      }
      pennant(-4,1,21+(id%3)*6,4,ph,id%3,5);
    }
    function rider(a){
      const {id,cycle,rot}=a,ph=tau*cycle;
      const maroon=id%2===0;
      const cloth=maroon?'#913126':'#15505b',shadow=maroon?'#511d2b':'#142b40';
      begin(-1,-80+cos(ph*2),1,-rot*.83+.08+.057*sin(ph));
      const e=2.26*cos(ph);
      line(13,-17,32,-7+e,'#3e2630',1.17);
      path('M-23 -6Q-14 -10 -11 -24L-12 -32L-6 -36L3 -36Q10 -33 8 -25L12 -12Q8 -9 3 -7L-1 2L-15 2Z',shadow);
      path('M-15 -14L-10 -29L-12 -33L-6 -36L3 -35L7 -24L11 -17L12 -12L8 -11L2 -15L3 -11L-6 -11L-5 -25L-13 -15Z',cloth);
      path('M-12 -32L-5 -37L3 -35L8 -32L7 -29L-.3 -32L-7 -28Z','#ad5938');
      path('M-6 -16L8 -15L7 -12L-7 -12Z','#d48541');
      path('M-6 -10Q6 -14 13 -7L17 1L12 13L7 10L7 1L-2 -2L-8 -3Z',shadow);
      path('M10 7L14 8L13 14L20 16L20 18L8 18Z','#221d28');
      path('M-11 -15L-6 -12L6 -4L12 4L8 7L-3 3L-18 7Z',cloth);
      path('M-19 7L-7 2L7 7L11 4','#efad61',1.02);
      line(3,-27,12,-17,cloth,6);line(11,-17,21,-16+e,shadow,4.7);
      line(18,-16+e,23,-16.3+e,'#c98145',2);
      line(5,-26,14,-17.5,'#f7c375',.78);
      begin(-.45,-37,1.05,.095*sin(ph-.7));
      travelerHead(id,maroon?'#d28a4d':'#b66a40',t*2.8+id,id%3===0);
      c.restore();c.restore()
    }
    function cloth(a){
      const {id,cycle,role}=a;
      const [face,reverse,edge]=[
        ['#95392b','#651f28','#ecac5d'],['#25425a','#152239','#d9ae66'],
        ['#9a3526','#531f2a','#e79d4f'],['#216062','#142d3d','#d3b472'],
        ['#94552a','#612636','#eeae57']
      ][id%5];
      if(id%3===0){
        path('M-24 -69Q2 -66 21 -72Q25 -58 20 -51L15 -48L12 -44L-9 -42L-19 -45L-23 -51Z',reverse);
        path('M-20 -68Q3 -64 18 -69L15 -52Q12 -47 -5 -47L-19 -48Z',face);
        path('M-21 -54L-19 -47Q-1 -43 13 -47L19 -52L20 -59M-16 -59L-15 -51L-5 -50L11 -52L13 -57',edge,1.01);
        for(let j=0;j<5;j++){
          const u=-13.8+6.43*j;
          poly([[u,-55],[u+2.1,-58.3],[u+4.2,-56.2],[u+1.7,-53.5]],edge)
        }
      } else if(id%3===1){
        path('M-24 -69Q-16 -65 -1 -69Q14 -67 24 -71L22 -58Q20 -44 2 -39L-12 -40Q-22 -44 -23 -53Z',reverse);
        path('M-20 -67Q-10 -62 1 -66L20 -67L17 -53Q12 -44 3 -42L-9 -43L-17 -47Z',face);
        path('M-19 -58L-18 -50Q-5 -39 9 -46L18 -53L20 -63M-16 -59L-12 -51L-3 -47L9 -51L15 -60',edge,.94);
        for(let j=0;j<7;j++){
          const u=1+5*cos(j*tau/7),v=-55+4.1*sin(j*tau/7);
          oval(u,v,1.47,1.1,edge,j*tau/7)
        }
        oval(1,-55,2.42,2.13,'#883e31')
      } else {
        path('M-25 -69Q-13 -76 -1 -72Q16 -77 23 -69L21 -53L15 -45L6 -44L1 -40L-15 -44L-21 -49Z',reverse);
        path('M-21 -69Q-7 -74 0 -69Q9 -72 18 -70L16 -51L9 -48L1 -44L-15 -49Z',face);
        path('M-22 -65L-18 -48L-12 -46L2 -42L17 -48L20 -65M-11 -64L-11 -53L.4 -47L12 -53L13 -67',edge,.88);
        path('M-7 -57L1 -65L8 -57L1 -51Z',reverse);
        path('M-4 -57L1 -62L5 -57L1 -53Z',edge);
      }
      const flutter=2.6*sin(cycle*tau+1);
      for(let j=-2;j<=2;j++){
        const x=j*7.63,y=-41.4-abs(j)*2;
        line(x,y,x+flutter-.65,y+4.63,reverse,1.44);
        oval(x+flutter-.65,y+4.63,1.11,1.35,edge)
      }
      if(role==='rider'){rider(a);return}
      const barley=id%2?'#8d472c':'#694033';
      begin(-1,-73,1,-.044+.033*cos(cycle*tau));
      if(id%3===0){
        path('M-24 -6L-6 -9L15 -7L22 -2L21 11L-17 11L-24 5Z','#452831');
        path('M-21 -5L-7 -6L16 -5L17 6L-20 7Z','#93633e');
        path('M-19 -5L-18 8M11 -6L11 8M-9 -6L-8 8M-19 2L17 1','#331d2b',1.28);
        path('M-21 -4L-3 -6L11 -5M-15 6L14 6','#e4a557',.78);
        line(-17,-4,-5,-21,'#392336',2);
        line(-8,-5,-1,-20,'#b57545',1.79);
        c.restore();return
      }
      path('M-24 7Q-25 -4 -17 -6L-10 -8Q-6 -14 8 -10L15 -6Q22 -8 24 1L20 13L10 11L4 13L-15 11L-21 9Z','#39252a');
      path('M-21 3L-21 -3L-18 -5L-9 -5L-5 -9L6 -10L10 -8L15 -6L20 -4L20 5L11 7L6 4L2 8L-9 6L-14 9Z',barley);
      path('M-17 -5Q-20 5 -14 9M-10 -5Q-11 3 -6 7M4 -10Q1 1 7 7M15 -6Q11 4 13 10','#e0a65d',1.18);
      path('M-20 4L-11 2L-3 4L8 .3L20 4M-8 -8L-5 2L-7 9','#231e2a',1.05);
      c.restore()
    }
    function camel(a,light){
      const {id,bob,cycle,shade:[main,dark,warm,rim]}=a;
      const ph=cycle*tau;
      leg(a,1,1);leg(a,0,1);
      begin(0,bob);
      const tail=sin(t*2.3+id);
      poly([[-32,-65],[-41,-54],[-42.6,-47],[-43+4*tail,-34],[-44+5*tail,-30]],main,2.2);
      oval(-44+5*tail,-30,2,5,dark,-.19+tail*.34);
      path('M-38 -59Q-39 -68 -32 -72Q-30 -83 -22 -90L-20 -94L-18 -92Q-10 -100 -7 -83L-1 -78Q5 -79 10 -87Q14 -95 18 -95L20 -93L22 -94Q29 -89 27 -80Q29 -74 34 -69L37 -55Q39 -43 28 -43L19 -44Q13 -40 4 -41L-8 -40L-18 -43L-31 -44Q-40 -52 -38 -59Z',main);
      path('M-38 -58Q-36 -70 -29 -71L-23 -86L-16 -93L-10 -87L-18 -88L-24 -78L-24 -68L-32 -62Z M6 -82L17 -93L24 -90L29 -72L21 -81L18 -86L13 -83Z',warm);
      path('M-30 -78L-18 -92L-13 -91L-7 -83M11 -88L18 -93L23 -90L31 -73',rim,1.28);
      path('M-37 -69L-34 -72L-36 -67L-38 -64L-35 -65L-34 -70L-31 -74L-28 -81L-28 -75L-24 -80L-21 -89L-20 -94L-16 -94L-14 -96L-12 -93L-10 -87L-13 -92L-18 -91L-23 -83Z M6 -81L10 -90L11 -88L15 -95L18 -94L23 -94L28 -86L27 -84L23 -88L19 -90L14 -87L9 -81Z',warm);
      path('M-35 -48Q-26 -63 -4 -58L21 -53L32 -56L26 -44L12 -43L-4 -40L-19 -44Z',dark);
      c.restore();
      leg(a,1,0);leg(a,0,0);
      begin(0,bob);
      // Curved neck, bridle, ear, muzzle. The head nods separately from the load.
      begin(25,-57,1,.058*sin(ph+.62)-.016*wind);
      path('M-7 -4L3 -14C9 -15 10 -4 15 -6C20 -9 18 -21 22 -27L21 -32L24 -31Q27 -37 33 -35L38 -32L44 -30L47 -27L46 -24L43 -23L35 -24L30 -23L28 -21Q31 -4 22 7L18 9L16 13L13 11L11 14L5 13L-3 11Z',main);
      path('M3 -12Q8 -10 13 -7L16 -7L13 -3L8 -3L4 3ZM20 -13L21 -25L24 -30L28 -34L35 -34L45 -29L46 -27L36 -28L33 -30L26 -29L25 -18L23 -14Z',warm);
      path('M-4 -1Q-.2 -6 2 -8L5 2L11 7L12 10L13 8L14 15L17 11L18 15L21 9L25 6L26 3L28 -5L31 -7L29 -3L26 6L22 9L20 14L18 13L17 16L15 14L13 17L10 12L8 16L6 11L5 13L2 9Z',dark);
      path('M29 -21L30 -15L27 -10L26 -15L24 -12L25 -19L27 -23L33 -25L35 -24L32 -21L32 -19L30 -20L31 -14Z',warm);
      path('M27 -34L32 -35L38 -32L45 -29L47 -26M31 -22L29 -19L29 -9L26 2',rim,1.04);
      path('M25 -30L20 -34L19 -39L23 -37L27 -32Z',dark);
      path('M20 -38L24 -35L26 -31',rim,.74);
      oval(33,-30.5,1.55,1.34,dark);oval(33.6,-31,.47,.45,'#f2bd78');
      line(41.3,-25.3,46,-25.5,dark,.87);oval(44.4,-28,.82,.48,dark);
      path('M26 -32Q27 -24 38 -23M38 -31L39 -23M28 -27L39 -26','#de914a',.92);
      path('M14 -7Q15 6 22 7L26 6L28 2L25 -1L22 2L19 -2L18 -9Z','#932b24');
      path('M13 -8Q14 .5 20 5L25 4L28 1','#ffc362',1.23);
      begin(19,8,1,.28*sin(ph+.6)+wind*.08);
      line(0,-1,0,5,'#503033',1.24);
      path('M-1.8 5L.4 4L2 5L2.5 8L-3 8Z','#f3b649');
      oval(0,8.4,.96,1.12,dark);
      flash(-.2,6,2.2+light*3.9,.23+.76*light);
      c.restore();c.restore();
      if(a.role==='rider')poly([[7,-98],[28,-82],[41,-76],[63,-81]],'#5d3230',.95);
      cloth(a);c.restore()
    }
    function guide(a,light){
      const {id,cycle,rot,bob,x,y,s}=a,ph=cycle*tau;
      const scarlet=id%2===0,cloth=scarlet?'#962e22':'#1b5760',shadow=scarlet?'#492031':'#14273a',pale='#e79646';
      for(let side=0;side<2;side++){
        const [p,lift]=step(cycle+side*.5,45,.59);
        const dy=clamp((height(x+p*s*cos(rot))-y)/(s*cos(rot))-p*sin(rot)/cos(rot),-5,5)-lift*8;
        const k=p*.61+lift*9+1;
        poly([[-4,-34+bob],[k-4,-18],[p-3,dy-3],[p-3,dy],[p+7,dy],[p+4,dy-2.8],[p+1,dy-5],[k+4,-17-lift*4],[5,-31]],'#231f2c');
        poly([[k+2,-14-lift*3.5],[p+1,dy-5],[p+6,dy-.5]],'#b26437',.69)
      }
      begin(0,bob,1,-rot*.52+.032*cos(ph));
      const u=17+4*cos(ph),v=-48+2.15*sin(ph);
      line(u-2,-103,u+1,-5,'#3b2731',2.01);
      line(u-2,-102,u,-50,'#c68142',.68);
      oval(u-2,-103,1.64,2.5,'#502227');
      pennant(u-2,-101,51,10,t*3.35+id,scarlet?0:2,6);
      pennant(u-2,-95,38,4,t*3.19+id-.9,scarlet?2:0,10);
      flash(u-2,-103,1.3+light*2.73,light*.95);
      line(3,-55,10,-45,shadow,7.5);line(10,-45,u,v,shadow,5);
      oval(u,v,2.4,2.67,'#c68242');
      path('M-21 -21Q-13 -31 -10 -47L-12 -56Q-7 -67 4 -65L11 -61L9 -54L8 -42L16 -20L14 -16L6 -21L6 -15L-7 -18L-15 -15L-12 -20Z',shadow);
      path('M-21 -22Q-10 -35 -9 -53L-10 -59L-3 -64L5 -63L10 -60L6 -50L5 -44L13 -23L7 -19L1 -23L2 -34L-6 -23L-13 -20L-6 -29Z',cloth);
      path('M-12 -58L-3 -66L4 -64L10 -61L11 -57L4 -59L.5 -56L-5 -57Z','#6f352c');
      path('M4 -63L9 -58L7 -46L14 -22M-17 -21L-5 -20L4 -21',pale,1.35);
      path('M-11 -43L8 -47L8 -42L-13 -39Z','#3e2130');
      line(-12,-40,9,-44,pale,1.06);
      begin(-5,-54,1,.14*sin(ph));
      path('M1 -3Q-5 -6 -7 3L-8 12L-15 19L-7 21L.3 11L3 1Z',shadow);
      path('M-14 18L-7 12L-6 9L-3 12L-9 20Z',cloth);
      oval(-15,18,2.3,2,'#ad663a');c.restore();
      begin(2,-69,1.055,.037*sin(ph));
      travelerHead(id,'#c5743d',t*3.23+id,false);c.restore();
      if(scarlet)pennant(-4,-60,47,6,t*3.28+id+.54,0,16);
      c.restore()
    }
    function caravan(notes,energy){
      const list=[],walk=wave(travel/span)*span;
      const home=tall?.781:W===1140?.78:.767;
      const L=W/base,slope=tall?.19:.312;
      for(let repeat=-2;repeat<=2;repeat++){
        for(let id=0;id<roles.length;id++){
          const [role,offset]=roles[id],q=(walk-offset+repeat*span)/L;
          if(q>1.05||q< -1.36)continue;
          const u=home+q*(1-.5*slope*(q+2*home-1));
          if(u<-.124||u>1.15)continue;
          const size=base*(1-.5*slope*(2*q+2*home-1));
          const scale=role==='guide'?.951:1+.052*sin(id*11);
          const x=W*u,rot=clamp(Math.atan((height(x+20*size)-height(x-20*size))/(40*size)),-.343,.25);
          const cycle=wave(travel/((role==='guide'?45:46)*scale)+id*.314);
          const bob=1.27*cos(cycle*2*tau+.76)+.47*sin(cycle*tau);
          list.push({id,x,y:height(x),s:size*scale,cycle,role,bob,rot,shade:coats[(id*3)%4]})
        }
      }
      list.sort((a,b)=>b.x-a.x);
      c.save();c.clip(clip);
      for(let j=0;j<list.length;j++){
        const a=list[j],{x,y,s,role,rot,cycle,bob}=a;
        const man=role==='guide',d=man?24:54,slant=sin(rot);
        begin(x,y,s,rot);
        const cast=clamp((x/W-.656)*223,-91,45);
        glow(.43*cast,5,d*1.47,10.25,'#9f4021',.45);
        glow(.031*cast,1,d*.98,4.46,'#612b2a',.41);
        c.save();c.globalAlpha*=.208;
        const end=cast,m='#572432';
        if(man){
          poly([[-10,0],[cast*.3-9,6],[cast*.6-11,11],[end-8.6,14],[end+2,16],[end+10,11],[cast*.3+8,6],[10,0],[3,0],[cast*.22,5],[-3,0]],m);
          line(13,0,end+18,17,m,1.32)
        }else{
          const sk=45*.71;
          poly([[-sk,0],[-sk+4,0],[.44*cast-19,6],[.46*cast+16,6],[sk-6,0],[sk+1,0],[.51*cast+28,6],[.68*cast+43,7.2],[end+56,13.2],[end+68,14.4],[end+53,15.1],[.63*cast+37,10],[.646*cast+28,10.6],[.96*cast+17,14],[.87*cast+2,14.3],[end-9,15],[end-29,12],[.63*cast-31,9.7]],m)
        }
        c.restore();c.restore();
        const lead=list[j-1];
        if(!man&&lead){
          const X=x+s*(64*cos(rot)+(80-bob)*slant),Y=y+s*((-81+bob)*cos(rot)+64*slant);
          const v=lead.role==='guide'?36:62;
          const U=lead.x+lead.s*((v===36?-16:-30)*cos(lead.rot)+v*sin(lead.rot)),V=lead.y-lead.s*(v*cos(lead.rot)+31*sin(lead.rot));
          if(U>X-5){
            c.beginPath();c.moveTo(X,Y);
            c.quadraticCurveTo((X+U)/2,(Y+V)*.5+20*s+abs(V-Y)*.27+sin(cycle*tau)*2,U,V);
            c.lineWidth=max(.89,s);c.strokeStyle='#5e3529';c.stroke()
          }
        }
      }
      for(const a of list){
        const {x,y,s,role,rot,id}=a;
        const light=clamp(energy*.21+notes[id%5]*1.3+notes[clamp(floor((x/W-.18)*7.75),0,4)]*.52);
        begin(x,y,s,rot);
        if(role==='guide')guide(a,light);else camel(a,light);
        c.restore()
      }
      for(const {x,y,s,id,cycle} of list){
        const v=wave(cycle*2);
        glow(x-s*(19+v*23),y-2,50*s,13*s,'#ffc265',(.17+.167*sin(v*PI))*(1+wind*.44));
        for(let m=0;m<13;m++){
          const u=wave(v*.5+cycle*.97+m*.314+id);
          const px=x+s*(cos(m*13.64)*18-27*u),py=y-1.1-s*sin(u*PI)*(1.85+4.61*abs(cos(m*19)));
          oval(px,py,.65*s,.46*s,'#ffe689ac')
        }
      }
      c.restore()
    }
    function air(energy){
      const dust=tall?54:128,bright=tall?.655:W===1140?.662:.642;
      glow(bright*W,tall?322:305,tall?142:224,tall?142:224,'#ffe8a1',.19*energy+.03+.022*sin(t*.79));
      for(let j=0;j<13;j++){
        const phase=wave(j*.3671-t*.014);
        const x=phase*W,y=451+33*cos(j*7.3+t*.24);
        glow(x,y,189*base,(15+6*sin(j*1.72+t*.38))*base,'#ffe7ab',(.112+wind*.052)*sin(PI*phase))
      }
      for(let j=0;j<dust;j++){
        const v=wave(j*.379547-t*(.021+.014*sin(j*91.9))*base);
        const x=v*W,y=420+cos(j*81.6+t*.51)*56+sin(j*1.384+t*.63)*21;
        const l=base*(2.1+sin(j*15)*1.3)*(1+.84*wind);
        c.save();c.globalAlpha*=.31*(1+.65*wind)*sin(v*PI);
        line(x,y,x+l*2.7,y-.29,'#ffefba',.85);c.restore()
      }
      // A distant hawk banks between the foothills and the sun.
      const flight=t*.098,q=t*2.24+2.4;
      const x=W*(.438+.118*sin(flight-.6)),y=302-32*cos(flight)+11*sin(.51*flight);
      begin(x,y,(tall?.53:.72)*(.95+.21*cos(flight)),.15*sin(q*.39)-.27*cos(flight));
      const w=7+3.8*cos(flight),lift=sin(q)*(.19+.79*ease(.68,1,cos(flight*3)));
      for(const side of [-1,1]){
        c.save();c.scale(side,1);
        const z=-6-7*lift - side*4.2*cos(flight);
        poly([[0,1.72],[w*.72,.21],[w*1.13,z*.71+.61],[w*2,z],[w*2.1,z-1.8],[w*1.77,z-1],[w*1.93,z-2.3],[w*1.33,z-1.19],[w,z-1.24],[w*.36,-2.28],[.33,-1.8]],'#25313d');
        c.restore()
      }
      path('M-1 -2L1.8 -2L2 -.7L3 -.4L1.5 1L-.4 2L-4 4L-5 2Z','#232f3f');c.restore();
    }
    function foreground(energy){
      for(let j=0;j<(tall?37:81);j++){
        const v=wave(j*.3467-t*(.008+.007*cos(j*17.2)));
        const x=v*W,y=spline(ridge,x/W)+sin(j*61.27+t*.37)*28+12;
        const f=sin(v*PI)*pow(abs(cos(t*.81+j*18.39)),3);
        const l=base*(.6+1.91*abs(sin(j*23.32)));
        c.save();c.globalAlpha*=min(1,f*(.66+.36*energy));
        oval(x,y,l,.51*l,'#ffd370',-.16);
        if(j%8===0)glow(x,y,l*4,l*3,'#ffb75c',f*.47);
        c.restore()
      }
    }
    function release(r,still){
      const {u,v,index,velocity:v0,phase}=r;
      const age=still?.71:r.age;
      const x=(w*u-dx)/sx,y=(h*v-dy)/sy;
      const fade=ease(3.56,1.73,age),force=(.75+.34*v0)*base;
      const d=u<.414?1:-1;
      const tr=age/3.56,open=.115+.885*ease(0,.91,age);
      const travel=force*(.58+tr)*age*32;
      const X=x+d*travel,Y=y-force*age*(v<.182?-17:47);
      const L=force*min(tall?234:326,W*.58);
      const ps=[];
      for(let j=0;j<=70;j++){
        const z=j/70,U=z*open,q=U*tau*1.511+phase*.26;
        const gust=sin(q*1.13-age*2.3);
        const turn=sin(PI*U),bend=q*.966-age*.647;
        const R=.199*turn;
        const px=X+d*L*(U+R*cos(bend+1.91));
        const py=Y+L*(U*(v<.187?.18:-.279)+R*sin(bend+1.91)+.089*gust*U+.067*turn*cos(16*U-age*1.7));
        ps.push([px,py,(.14+.86*sin(PI*z))*(.236+.76*sin(13*U-3.87*age+phase))])
      }
      band(ps,silk[index],force*(19+7*v0)*(.67+.33*open),fade*.955);
      const A=fade*ease(0,.27,age);
      for(let j=0;j<29;j++){
        const frac=wave(j*.19155+age*.46),i=floor(frac*70),p=ps[i];
        const r=force*(.52+1.43*pow(abs(cos(4.6*age+21*j)),8));
        const px=p[0]+sin(j*6.78+age*1.38)*16*force,py=p[1]+cos(j*27.39+age*2.75)*18*force;
        if(j%4===0)flash(px,py,r,A*sin(frac*PI));
        else{c.save();c.globalAlpha*=.84*A;oval(px,py,r,r*.74,'#fff1a5');c.restore()}
      }
      const j=ps[70];flash(j[0],j[1],2.46*force,.74*fade);
      flash(x,y,(3+7*ease(0,.5,age))*force,ease(1.06,0,age));
    }
    return {
      resize,
      press({x,y,index,velocity}){
        if(ribbons.length>=5)ribbons.shift();
        ribbons.push({u:x,v:y,index,velocity,phase:index*2.19+sin(t),age:0})
      },
      draw({time,dt,still,energy,notes,pointer}){
        t=still?0:time;
        travel=t*pace;
        wind=still?0:energy*.57+(pointer.active?.16:0)+.18*sin(t*.69);
        c.save();c.translate(dx,dy);c.scale(sx,sy);
        c.lineCap='round';c.lineJoin='round';
        c.drawImage(image,0,0,W,1000);
        air(energy);caravan(notes,energy);foreground(energy);
        for(let i=ribbons.length-1;i>=0;i--){
          const r=ribbons[i];r.age+=dt;
          if(r.age> (still?.57:3.56)){ribbons.splice(i,1);continue}
          release(r,still)
        }
        c.restore()
      },
      destroy(){ribbons.length=0;cache.clear();image=clip=null}
    }
  };
  window.GuoyueScenes[key].assets = ratio => [source(sizeFor(ratio))];
})();
