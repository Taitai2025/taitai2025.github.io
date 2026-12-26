/* 竞渡 • Red and blue crews seen from the water.
   The oars, rowers, helmsmen, drumsticks and pennants share one set
   of boat coordinates. Only the lacquered hulls and river are plates. */
(() => {
  'use strict';
  const {PI,sin,cos,sqrt,pow,abs,max,min,floor,exp,atan2}=Math;
  const TAU=PI*2,clamp=(x,a=0,b=1)=>min(b,max(a,x)),frac=x=>x-floor(x);
  const ease=x=>(x=clamp(x))*x*(3-2*x);
  const shore=r=>r<.94?'dragon-gold-tall.webp':'dragon-gold.webp';
  const redName='dragon-red.webp',blueName='dragon-blue.webp';
  const key='dragon';
  (window.GuoyueScenes ||= {})[key]=({ctx:p,asset})=>{
    let w,h,u,r,dpr,tall,land,k,bank,offset,glint,viewY;
    let t=0,speed=0,stroke=0,lead=0,surge=0,hurry=0,follow=0,noise=14782,hit=-10,flair=0;
    const table=Array.from({length:4096},()=>((noise=Math.imul(noise,1664525)+1013904223>>>0)/4294967296));
    const a=i=>table[i&4095];
    const marks=new Map(),cheers=[];
    const path=d=>{
      if(!marks.has(d)) marks.set(d,new Path2D(d));
      return marks.get(d);
    };
    const color=(g,x1,y1,x2,y2,...stops)=>{
      const grad=g.createLinearGradient(x1,y1,x2,y2);
      stops.forEach((c,i)=>grad.addColorStop(i/(stops.length-1),c));
      return grad;
    };
    function tone(g,fill,line,width=1){
      if(fill){g.fillStyle=fill;g.fill()}
      if(line){g.lineWidth=width;g.strokeStyle=line;g.stroke()}
    }
    function draw(g,d,fill,line,width=1){
      const shape=path(d);
      if(fill){g.fillStyle=fill;g.fill(shape)}
      if(line){g.lineWidth=width;g.strokeStyle=line;g.stroke(shape)}
    }
    function line(g,c,width,x1,y1,x2,y2){
      g.beginPath();g.moveTo(x1,y1);g.lineTo(x2,y2);
      g.strokeStyle=c;g.lineWidth=width;g.stroke();
    }
    function arc(g,c,width,x1,y1,cx,cy,x2,y2){
      g.beginPath();g.moveTo(x1,y1);g.quadraticCurveTo(cx,cy,x2,y2);
      g.strokeStyle=c;g.lineWidth=width;g.stroke();
    }
    function spot(g,x,y,rx,ry,c,angle=0){
      g.beginPath();g.ellipse(x,y,rx,ry,angle,0,TAU);g.fillStyle=c;g.fill();
    }
    function aura(tone){
      const im=document.createElement('canvas');im.width=im.height=152;
      const g=im.getContext('2d'),grad=g.createRadialGradient(76,76,0,76,76,76);
      grad.addColorStop(0,tone+'ff');grad.addColorStop(.21,tone+'b8');
      grad.addColorStop(.53,tone+'48');grad.addColorStop(1,tone+'00');
      g.fillStyle=grad;g.fillRect(0,0,152,152);return im;
    }
    const sun=aura('#fff39d'),shade=aura('#144145'),flare=aura('#fff7c1');
    function glow(g,im,x,y,rx,ry,alpha){
      const old=g.globalAlpha;g.globalAlpha=old*clamp(alpha);
      g.drawImage(im,x-rx,y-ry,rx*2,ry*2);g.globalAlpha=old;
    }
    const teams=[
      {primary:'#d93618',dark:'#961f13',light:'#ff7943',trim:'#ffe18c',sash:'#df4623',cloth:'#f7e2bb',shadow:'#ca946b',ink:'#57331f',blade:'#ad3020',wood:'#692b1b'},
      {primary:'#165075',dark:'#112c4e',light:'#459398',trim:'#f5dc8f',sash:'#1c79ad',cloth:'#d6e4cd',shadow:'#789788',ink:'#192f32',blade:'#126477',wood:'#523521'}
    ];
    const skin=[
      ['#d88850','#f9bd7c','#914e32'],
      ['#d58c54','#fbc685','#8e4d2e'],
      ['#e29c68','#ffc991','#9f5636'],
      ['#be7448','#e6a46e','#773f2e']
    ];
    // Pigment granulation ties the small moving figures to the silk surface.
    const silk=document.createElement('canvas');
    silk.width=193;silk.height=193;
    const silkCtx=silk.getContext('2d'),tex=silkCtx.createImageData(193,193);
    for(let i=0;i<193*193;i++){
      const light=a(i*163)>.53;
      tex.data[4*i]=light?251:84;tex.data[4*i+1]=light?217:48;tex.data[4*i+2]=light?158:21;
      tex.data[4*i+3]=floor(2+31*a(i*73)+((i%3)===0?5:0));
    }
    silkCtx.putImageData(tex,0,0);
    function boat(back){
      const image=asset(back?blueName:redName),canvas=document.createElement('canvas');
      const g=canvas.getContext('2d');
      // The dragon heads turn up at different points along their gunwales.
      return {g,canvas,image,grain:g.createPattern(silk,'repeat'),back,team:teams[+back],deck:back?67:51,count:back?9:10,
        paddles:[],length:0,scale:1,phase:0,x:0,y:0};
    }
    const red=boat(false),blue=boat(true);
    function resize(width,height,scale){
      w=width;h=height;r=w/h;dpr=scale||1;u=max(.31,min(w/890,h/841));
      tall=r<.94;land=asset(shore(r));
      k=max(w/land.naturalWidth,h/land.naturalHeight);
      viewY=(h-k*land.naturalHeight)*(tall?.39:.328);
      bank=viewY+k*(tall?722:361);
      red.length=min(h*1.29,w*(tall?.909:.8),max(w*.684,h*.986));
      blue.length=red.length*(tall?.753:.674);
      for(const v of [blue,red]){
        const z=min(1.19,v.length*dpr/2172*(dpr>1.25?1:1.48));
        v.canvas.width=Math.ceil(2400*z);v.canvas.height=Math.ceil(483*z);
        v.scale=v.canvas.width/2400;
      }
    }

    // Silk streamers are paired tapered curves along a travelling wave.
    function pennantTail(g,x,y,length,width,phase,dy,color,high,direction=-1){
      g.beginPath();
      for(let side=-1;side<=1;side+=2){
        for(let j=0;j<=11;j++){
          const f=side===-1?j/11:1-j/11;
          const dx=direction*length*f;
          const v=y+f*dy+width*(cos(phase-8.9*f)*1.6+sin(phase*.68-5.21*f)*.9)*f;
          const yy=v+side*width*(1-f)*.73;
          if(side<0&&j===0)g.moveTo(x+dx,yy);
          else g.lineTo(x+dx,yy);
        }
      }
      g.closePath();tone(g,color,high,width*.083);
    }
    function face(g,team,s,j,far=false){
      const hair='#2c2520';
      draw(g,'M-11 5 L-8 20 L1 21 L7 15 L7 8Z',s[0],'#673221',1.1);
      draw(g,'M-7 -12 Q8 -16 12 -9 L14 -3 L17 1 L14 3 L14 7 L12 10 Q4 14 -8 7Z',
        s[1],s[2],1.3);
      draw(g,'M-9 -7 L3 -8 L2 -3 L0 7 L8 11 L6 14 L-9 8Z',s[0]);
      draw(g,'M-11 6 Q-19 -5 -11 -14 Q1 -23 12 -10 L12 -6 L1 -5 L-1 1 L-4 0 L-5 7Z',hair);
      spot(g,-7,-16,6.8,5.75,hair,-.28);
      spot(g,-3,2,2.6,3.6,s[1],-.23);
      draw(g,'M-13 -10 Q3 -13 12 -10 L12 -6 Q-1 -8 -14 -4Z',team.primary,team.dark,.74);
      draw(g,'M5 -3 L12 -2 M7 0 L11 .1 M10 6 L14 5',null,'#472e23',1.28);
      if(!far){
        line(g,team.trim,.96,-13,-6.3,9.4,-7.8);
        draw(g,'M-9 -17 Q-5 -22 -2 -16 M-11 -11 L-6 -14',null,'#927252',1.1);
        draw(g,'M-5 -13 Q2 -15 7 -11 M-6 -2 Q-1 -1 -2 3',null,'#bd8c57',1.04);
        if(j%4===1)draw(g,'M5 3 Q11 4 13 5 M5 10 L10 14 L11 10',null,'#542c1c',1.46);
      }
    }

    // A two-link arm ends at a grip on the shaft. The raised arm is
    // foreshortened while the closer one bends beside the body.
    function arm(g,s,ax,ay,hx,hy,upper,thick=1){
      const dx=hx-ax,dy=hy-ay;
      const d=max(.01,sqrt(dx*dx+dy*dy));
      const bend=min(upper?11:29,sqrt(max(19,39.7**2-(d*d*.25))));
      const ex=(ax+hx)*.5-dy/d*bend,ey=(ay+hy)*.5+dx/d*bend;
      g.beginPath();g.moveTo(ax,ay);g.lineTo(ex,ey);g.lineTo(hx,hy);
      tone(g,null,'#643322',14.2*thick);tone(g,null,s[0],11.7*thick);
      line(g,s[1],6.4*thick,ax,ay-2,ex,ey-2.5);
      line(g,s[1],4.5*thick,ex,ey-2,hx,hy-1);
      line(g,'#863e26a6',1.6*thick,ax+2,ay+4,ex,ey+4);
      if(!upper){
        line(g,s[2],2.4*thick,ex*.29+hx*.71-2,ey*.29+hy*.71-3,ex*.29+hx*.71+3,ey*.29+hy*.71+4);
      }
    }
    function tunic(g,team,dark,j){
      const shadow=dark?team.dark:team.shadow;
      const main=color(g,-22,-54,25,-47,shadow,dark?team.primary:team.cloth,
        dark?team.light:'#fff3d3',dark?team.primary:team.cloth,shadow);
      draw(g,'M-23 3 L-21 -20 Q-16 -39 -23 -60 Q-27 -82 -10 -92 L7 -97 L20 -89 Q32 -72 23 -53 L17 -24 L24 -6 L20 7Z',main,team.ink,1.8);
      draw(g,'M-19 -65 L-12 -48 L2 -40 L-9 -41 L0 -34 L17 -37 L0 -28 L-14 -27 L-15 -15 L13 -25 L20 -19 L-15 0 L-23 -4 L-20 -37Z',shadow);
      draw(g,'M-19 -77 Q-18 -90 -4 -91 L4 -94 L11 -84 L20 -76 L23 -66',null,dark?team.trim:team.primary,3.2);
      draw(g,'M-19 -15 L21 -23 L22 -11 L-22 -3Z',dark?team.trim:team.primary,team.dark,1.2);
      draw(g,'M-18 -13 L16 -20 M-10 -30 L4 -35 M10 -61 L21 -69',null,'#fff1cbb3',1.6);
      draw(g,'M-8 -76 L-2 -63 L-4 -48 L2 -54 L-1 -46 M-13 -32 L5 -44 M11 -33 L-1 -31 M-17 -18 L-8 -23',null,shadow,1.6);
      draw(g,'M-16 -18 L7 -24 M-21 -51 L-20 -43 M10 -78 L20 -70',null,'#fff4c999',1.28);
      if(j%3===0)draw(g,'M-20 -9 L-31 -1 L-39 8 L-22 2 L-16 -6',team.sash);
    }
    function shaft(g,x,y,rad,project,team){
      g.save();g.translate(x,y);g.rotate(-rad);g.scale(1,project);
      line(g,team.ink,7.2,0,0,0,151);
      line(g,'#cd8545',4.9,0,0,0,151);
      line(g,'#ffdd8a',1.7,-1.3,1,-1.3,149);
      draw(g,'M-3 126 Q-13 133 -13 146 L-12 191 Q-5 195 10 192 L11 147 Q10 133 3 126Z',
        team.blade,team.ink,1.85);
      draw(g,'M-11 146 L-6 139 L-5 188 L-11 190Z',team.light);
      draw(g,'M-10 143 Q-1 137 10 143 L10 148 Q0 143 -11 148Z',team.trim);
      line(g,'#ffce71',1.73,-1,127,-1,184);
      line(g,team.wood,6,-6,0,6,0);
      g.restore();
    }
    function paddler(v,j,far,phase){
      const {g,team,back,deck}=v;
      const s=skin[(j+(back?2:0)+(far?1:0))%4];
      const q=TAU*phase+sin(1.22*j)*.077+(far?.073:0)+sin(5.329*j+v.cycle*2.21)*.029;
      const drive=sin(q),reach=cos(q);
      const tilt=.182+reach*.504+sin(j*31)*.046;
      const scale=.949+a(121+j)*.111-(far?.051:0);
      const x=338+j*(back?113:118)+(far?42:0),y=-deck-(far?16:0)-2;
      const shoulderX=79*sin(tilt),shoulderY=-79*cos(tilt);
      const hx=shoulderX+48-reach*14,hy=-105+drive*19;
      // A raised paddle comes back edge-on and clear of the water.
      const rad=-.27+.565*reach;
      const projection=1+.035*drive-.171*min(0,drive)**2;
      const rightX=hx+sin(rad)*63*projection,rightY=hy+cos(rad)*63*projection;
      const dark=far?j%5!==1:j===2||j===3||j===6||j===8;
      g.save();g.translate(x,y);g.scale(scale,scale);
      if(far)g.globalAlpha=.94;
      draw(g,'M-15 -10 Q5 -6 31 -22 Q49 -26 49 -10 L47 9 L-19 12Z',team.dark,team.ink,1.6);
      arm(g,s,shoulderX+7,shoulderY-1,hx,hy,true,.92);
      g.save();g.rotate(tilt);tunic(g,team,dark,j);g.restore();
      g.save();g.translate(shoulderX+12+6*sin(tilt),shoulderY-24+5*tilt);
      g.rotate(tilt*.32-.09+sin(j*17)*.065);
      arc(g,team.primary,4.9,-10,-7,-28,-5+6*sin(7*t+j),-38,-11+7*sin(8*t+j));
      arc(g,team.sash,2.77,-10,-7,-21,-8,-34,-4+sin(9*t+j)*4.7);
      face(g,team,s,j,far);g.restore();
      shaft(g,hx,hy,rad,projection,team);
      spot(g,hx,hy,8,6,s[1],.16);
      line(g,s[2],1.6,hx-4,hy+1,hx+5,hy+3);
      arm(g,s,shoulderX-5,shoulderY,rightX,rightY,false);
      spot(g,rightX,rightY,6.8,7.5,s[1],-.18);
      line(g,s[2],1.5,rightX+2,rightY+4,rightX+5,rightY-2);
      line(g,s[1],3.1,shoulderX-7,shoulderY-4,shoulderX-1,shoulderY+1);
      g.restore();
      if(!far){
        const bladeY=y+scale*(hy+cos(rad)*projection*192);
        const pointX=x+scale*hx+Math.tan(rad)*min(7-y-scale*hy,bladeY-y-scale*hy);
        v.paddles.push({x:x+scale*hx,y:y+scale*hy,rad,projection:scale*projection,pointX,bladeY,q});
      }
    }


    function banner(v){
      const {g,team,back,deck}=v;
      const x=back?267:270,y=-deck-277-(back?4:28);
      const phase=t*6.55+(back?1.3:0)+sin(TAU*v.phase)*.24;
      g.save();g.translate(x,y);g.rotate(-.074+.012*sin(phase));
      line(g,team.ink,7,0,-18,0,-y-20);
      line(g,'#e5ad5a',2.3,-1,-17,-1,-y-20);
      draw(g,'M0 -37 Q14 -23 0 -12 Q-12 -23 0 -37Z','#f2b42b',team.wood,1.2);
      spot(g,-1,-23,2.7,5.3,'#fff2ad');
      draw(g,'M0 -15 Q-29 -31 -19 -5 Q-12 -2 0 -10Q28 1 18 -17 Q10 -22 0 -15Z',
        team.primary,team.dark,1.4);
      pennantTail(g,-7,-14,128,8,phase,-6,team.primary,team.light);
      pennantTail(g,-9,-12,96,4.8,phase+1.44,-4,team.light,team.trim);
      const length=back?149:171;
      const Y=f=>9*f+f*(12.8*sin(phase-6.9*f)+5.8*sin(.63*phase-7*f));
      const size=f=>105-53*f-f*f*19;
      function strip(v0,v1,fill,outline,width=1.2){
        g.beginPath();
        for(let j=0;j<=20;j++){
          const f=j/20;
          const yy=Y(f)+v0*size(f);
          if(j===0)g.moveTo(0,yy);else g.lineTo(-f*length,yy);
        }
        for(let j=20;j>=0;j--){
          const f=j/20;g.lineTo(-f*length,Y(f)+v1*size(f));
        }
        g.closePath();tone(g,fill,outline,width);
      }
      strip(0,1,color(g,0,0,-length,20,team.primary,team.light,team.primary,team.dark,team.primary),team.dark,1.4);
      strip(.04,.082,team.trim);strip(.91,.97,team.trim);
      line(g,team.trim,3.3,-7,7,-7,96);
      for(let j=0;j<10;j++){
        const f=j*.091+.06;
        line(g,j%2?team.trim:team.dark,1.3,-f*length,Y(f)+.95*size(f),-f*length-8,Y(f)+size(f)+7);
      }
      // Embroidered sun, cloud tails and braided trim.
      g.save();g.translate(-48,47+Y(.26));
      g.rotate(.15*sin(phase-1.8));
      spot(g,0,0,21,21,team.trim);
      spot(g,0,0,17,17,team.primary);
      draw(g,'M-10 1 Q4 18 11 -1 Q10 -12 -2 -11 Q-13 -10 -5 -2 Q2 4 4 -2 M-15 -11 Q-39 -16 -52 -3 Q-62 4 -80 -4 M-16 1 Q-31 -6 -43 3 Q-53 10 -66 8 M-19 12 Q-32 7 -41 14',null,team.trim,3.1);
      g.restore();
      pennantTail(g,-length+1,Y(1)+4,117,10,phase-6.4,-4,team.primary,team.trim);
      pennantTail(g,-length+1,Y(1)+27,132,8,phase-4.75,16,team.primary,team.light);
      g.restore();
    }
    function trousers(g,team){
      draw(g,'M-17 -94 Q-30 -74 -31 -52 Q-34 -36 -53 -8 L-37 3 L-17 -9 L-2 -46 L10 -62 Q27 -49 34 -6 L54 -7 Q58 -28 45 -55 L24 -96Z',
        team.dark,team.ink,2.5);
      draw(g,'M-12 -63 Q-25 -51 -32 -27 M-13 -73 L-22 -38 M18 -66 L42 -37 M33 -46 L41 -12',null,team.light,3);
      draw(g,'M-52 -12 L-63 1 L-32 2 L-32 -10 M38 -13 L34 0 L65 0 L57 -11Z','#4d2d1e',team.ink,2);
      draw(g,'M-57 1 L-33 0 M36 -1 L64 0',null,team.trim,2.5);
    }
    function drummer(v){
      const {g,team,deck,back}=v;
      const q=v.phase*TAU;
      const x=back?1516:1701,y=-deck-1;
      const impact=back?0:exp(-max(0,t-hit)*9.4);
      const s=skin[1];
      g.save();g.translate(x,y);g.scale(-1,1);
      // Both sticks articulate around their respective wrists.
      const l=pow(.5+.5*cos(q-.26),2.3);
      const strike=max(impact,l);
      const sway=.16+.15*strike;
      const ax=sin(sway)*79,ay=-85-79*cos(sway);
      trousers(g,team);
      g.save();g.translate(0,-84);g.rotate(sway);tunic(g,team,true,0);g.restore();
      g.save();g.translate(ax+12,ay-24);g.rotate(.18);
      pennantTail(g,-8,-8,55,4.3,t*9.13,9,team.primary,team.trim,1);
      face(g,team,s,1);g.restore();
      // Wooden trestle, vermilion leather body, hide, brass nails and rope.
      line(g,team.wood,9,65,-73,56,2);line(g,team.wood,9,144,-73,154,2);
      line(g,team.wood,7,62,-11,144,-37);line(g,team.wood,7,65,-37,148,-12);
      draw(g,'M49 -118 Q35 -89 54 -61 Q105 -49 152 -61 Q167 -81 158 -119Z',
        color(g,48,-80,157,-80,'#641c11','#d03812','#fd682d','#a21b0f','#632215'),'#5a2b17',2.1);
      draw(g,'M47 -108 Q113 -93 160 -108 M52 -69 Q109 -56 153 -70',null,'#fee08a',5.4);
      draw(g,'M61 -97 L79 -74 L98 -94 L117 -73 L139 -97 L151 -77',null,'#ffe0a0',2.9);
      for(let j=0;j<11;j++)spot(g,54+10*j,-106+6*sin(PI*j/10),2.3,2.3,'#ffe498');
      spot(g,103,-118,55.5,10.4,'#5b2415');spot(g,103,-119,53.1,9.3,'#f9da86');
      spot(g,107,-120,45,6.3,'#fff1ba');
      glow(g,flare,103,-122,148,72,.68*impact);
      for(let j=0;j<2;j++){
        const amount=j?max(impact,pow(.5-.5*cos(q-.26),1.95)):strike;
        const hx=61+7*amount+8*j,hy=-177+20*amount+5*j;
        const angle=-1.18+.56*j+amount*(1.91-.63*j);
        const tx=hx+54*cos(angle),ty=hy+54*sin(angle);
        arm(g,s,ax+(j?1:-5),ay+4,hx,hy,!j,.98);
        line(g,'#6c3318',5.9,hx-7*cos(angle),hy-7*sin(angle),tx,ty);
        line(g,'#ecbd63',2.3,hx,hy-1,tx,ty-1);
        spot(g,tx,ty,7.7,7.7,'#8c2c16');spot(g,tx+.8,ty-1,5,5,'#d14619');
        spot(g,hx,hy,6.8,6.6,s[1]);
      }
      g.restore();
    }
    function pilot(v){
      const {g,deck,team}=v;
      const s=skin[2],q=v.phase*TAU;
      g.save();g.translate(255,-deck-3);
      trousers(g,team);
      const tilt=.091+.088*sin(q);
      g.save();g.translate(0,-87);g.rotate(tilt);tunic(g,team,false,0);g.restore();
      const ax=tilt*81,ay=-164+3*sin(q);
      g.save();g.translate(ax+13,ay-24);g.rotate(-.08);
      pennantTail(g,-9,-8,49,4,t*8.6,-2,team.sash,team.light);
      face(g,team,s,3);g.restore();
      const hx=35+12*sin(q),hy=-105+11*cos(q);
      const ex=-201+23*sin(q),ey=deck+7;
      line(g,'#4b281c',9.8,hx+17,hy-12,ex,ey);
      line(g,'#e7ac60',3.8,hx+15,hy-13,ex-1,ey-2);
      g.save();g.translate(ex,ey);g.rotate(atan2(hy-ey,hx-ex));
      draw(g,'M-3 -7 L58 -11 Q78 -11 94 -2 L96 3 Q74 10 48 10 L-3 8Z',
        team.blade,team.ink,1.7);
      draw(g,'M0 -5 L90 -1 M10 3L64 1',null,team.trim,2.3);
      g.restore();
      arm(g,s,ax+6,ay,hx,hy,true,.94);
      arm(g,s,ax-4,ay,hx-27,hy+22,false);
      spot(g,hx,hy,7,7,s[1]);spot(g,hx-27,hy+22,7,7,s[1]);
      g.restore();
    }
    function beard(v){
      if(v.back)return;
      const {g}=v;
      // The carved dragon carries a pair of fine ceremonial whiskers.
      const c=sin(6.34*t),d=sin(5.37*t+1.83);
      for(let j=0;j<2;j++){
        g.beginPath();g.moveTo(2094+j*14,-182+j*4);
        g.bezierCurveTo(2157,-136-j*22,2104+23*c,-91+j*20,2053,-120+11*d+j*32);
        g.bezierCurveTo(1992,-150+25*d+j*30,1940,-112+j*12,1911-12*j,-126+18*c);
        tone(g,null,'#a0491d',4);tone(g,null,'#ffe896',2.4);
      }
      pennantTail(g,1991,-82,188,13,t*7.6,21,'#c61f0d','#ffd365');
      pennantTail(g,1981,-84,136,6,t*6.7+1.85,8,'#ff4d1c','#fdad42');
      spot(g,1981,-84,12,9,'#ef3820',.35);
      glow(g,flare,2064,-182,44,32,.23+.18*sin(2.75*t));
    }
    function crew(v){
      const {g,deck,team,back,scale,count}=v;
      g.setTransform(1,0,0,1,0,0);
      g.clearRect(0,0,v.canvas.width,v.canvas.height);
      g.setTransform(scale,0,0,scale,trim*scale,high*scale);
      g.lineCap=g.lineJoin='round';v.paddles.length=0;
      banner(v);
      // Seat planks behind the crew connect the drum stand to the gunwale.
      g.fillStyle=team.wood;g.fillRect(204,-deck-9,1717,17);
      line(g,team.trim,2,210,-deck-9,1918,-deck-9);
      line(g,team.dark,3,221,-deck-3,1910,-deck-3);
      g.save();g.beginPath();g.rect(-90,-444,2400,436-deck);g.clip();
      for(let i=0;i<count;i++)paddler(v,i,true,v.phase);
      g.restore();
      pilot(v);drummer(v);
      g.save();g.beginPath();g.rect(-90,-444,2400,452);g.clip();
      for(let i=0;i<count;i++)paddler(v,i,false,v.phase);
      g.restore();
      g.drawImage(v.image,0,-460);
      beard(v);
      // Oars belonging to the near bank of paddlers cross the gunwale.
      g.save();g.beginPath();g.rect(0,-deck-1,2172,deck+12);g.clip();
      for(const o of v.paddles)shaft(g,o.x,o.y,o.rad,o.projection,team);
      g.restore();
      if(v.grain){
        g.save();g.globalCompositeOperation='source-atop';
        g.setTransform(1,0,0,1,0,0);g.fillStyle=v.grain;
        g.fillRect(0,0,v.canvas.width,v.canvas.height);g.restore();
      }
    }


    const trim=167,high=418;
    function reflection(v){
      const {canvas:im,scale}=v;
      glow(p,shade,1108,6,1218,97,.88);
      glow(p,shade,1880,7,191,97,.29);
      const step=max(4,1.68*2172/v.length);
      for(let y=0,i=0;y<362;y+=step,i++){
        const f=y/362;
        const dx=(7+54*f)*(sin(t*3.6-i*1.2)*.94+cos(t*5.78+i)+sin(t*2+i*.39));
        const d=high-13-y-(13*f+4)*cos(t*3.92+i*3);
        p.globalAlpha=(1-f)**.54*(.24+.135*cos(t*3.75+i*2));
        p.drawImage(im,0,d*scale,im.width,step*scale,-trim+dx,y*.61+6,2400,step*.52);
      }
      p.globalAlpha=1;
    }
    // A broken pressure wave, oar eddies and spray are drawn on top of
    // the reflection. Droplets describe parabolas from the blades.
    function foam(x,y,scale,angle,opacity){
      p.save();p.translate(x,y);p.rotate(angle);p.scale(scale,scale);
      p.globalAlpha=opacity;
      draw(p,'M-106 17 Q-57 15 -31 4 C-5 -5 9 -40 54 -23 Q36 -27 30 -20 Q54 -18 60 -4 Q46 -12 39 -7 Q19 -7 22 -1 Q31 0 36 11 Q15 5 9 9 Q-16 20 -106 17Z',
        '#bcead6ba','#e9ffe6af',2.2);
      draw(p,'M-93 16 C-53 10 -31 10 -11 -7 Q6 -24 25 -23 Q14 -23 6 -8 Q21 -13 37 -11 Q14 -5 9 5 Q-18 18 -93 16Z','#5faf9a9e');
      draw(p,'M-98 17 Q-15 10 5 -18 Q16 -29 46 -24 M-36 16 Q-8 13 2 5 Q8 -7 40 -11 M-28 20 Q22 14 31 9',null,'#fffeebc6',2.2);
      p.restore();
    }
    function hullWake(v){
      const motion=v.phase*TAU;
      const ex=54+23*sin(motion);
      for(let j=0;j<3;j++){
        const f=frac(v.cycle+j/3);
        p.globalAlpha=.83*(1-f);
        p.beginPath();p.ellipse(ex-89*f,8+9*f,32+110*f,5+13*f,0,.23,5.97);
        tone(p,null,'#e7fbd9',3.65);
      }
      p.globalAlpha=1;
      for(let i=0;i<46;i++){
        const f=frac(v.cycle*.42+a(i+124));
        const y=8+a(730+i)*(18+100*f);
        const x=2014-f*2442+a(i)*35;
        const len=63+196*a(i*6);
        p.globalAlpha=(1-f)*(.46+.52*a(i+543));
        arc(p,i%5===0?'#175e588c':i%2?'#ffedaf':'#fffde0',1.2+3.1*a(i+67),
          x,y,x-len*.35,y+6*sin(i+t*2),x-len,y+sin(i)*7+5);
      }
      p.globalAlpha=1;
      for(let i=0;i<4;i++){
        const f=frac(v.cycle*.38+i*.25);
        p.globalAlpha=.72*(1-f);
        p.beginPath();p.moveTo(2023+44*f,-6+16*f);
        p.bezierCurveTo(1968,24+31*f,1771,39+49*f,1174,58+81*f);
        tone(p,null,i%2?'#fff5b2':'#fff9dc',3.9*(1-f)+1.8);
        p.beginPath();p.moveTo(546,27+f*22);
        p.bezierCurveTo(130,44+49*f,-179,35+53*f,-516,72+78*f);
        tone(p,null,'#fffade',4.4);
      }
      p.globalAlpha=1;
      // Turquoise trough and feathered white crest under the dragon chin.
      p.beginPath();p.moveTo(1994,-2);
      p.bezierCurveTo(2057,-8,1998,-41+sin(motion)*6,2092,-39+sin(motion)*6);
      p.quadraticCurveTo(2065,-32,2052,4);
      p.bezierCurveTo(2028,27,1869,22,1721,27);
      p.lineTo(1905,3);p.closePath();
      tone(p,'#8ad4b1aa','#fff3c7',3);
      for(let j=0;j<8;j++){
        const f=frac(v.cycle*.81+j*.125);
        foam(2038-f*358,3+f*14+4*sin(2*motion+1.62*j),1.99-1.46*f,-.19+.12*f,.58*(1-f));
      }
      for(let j=0;j<34;j++){
        const f=frac(v.cycle*.8+a(j));
        let x=1964+118*a(147+j)-f*178;
        let y=8-25*a(898+j)+8*cos(motion+.42*j);
        p.globalAlpha=(1-f)*.92;
        arc(p,j%2?'#fff8db':'#d7ffde',1.6+4.1*a(j),x,y,x+23,y-28*a(j+121),x+52,y-42*a(j+343));
      }
      for(let j=0;j<39;j++){
        const f=frac(v.cycle*(.77+a(j+7)*.49)+a(j*46));
        const x=2031+(a(j+131)-.59)*220*f;
        const y=4-(30+69*a(487+j))*4*f*(1-f);
        p.globalAlpha=.86*(1-f);
        const size=1.9+4.1*a(239+j);
        spot(p,x,y,size*.78,size*1.64,'#fff9d5',f*3-1.51);
      }
      p.globalAlpha=1;
      for(let i=0;i<v.paddles.length;i++){
        const o=v.paddles[i],f=frac(o.q/TAU+.072);
        const mag=v.back?.82:1.17+.43*speed;
        const x=o.pointX;
        const crest=clamp((o.bladeY+34)/40);
        if(crest>.07)foam(x-11,5,.7+.18*sin(i+motion),.024*cos(i),crest*.72);
        if(o.bladeY>-8){
          spot(p,x,9,31,5,'#dafde7d8');
          spot(p,x,8,17,4,'#598970');
        }
        p.globalAlpha=.84*(1-f);
        const cx=x-62*f,wr=17+97*f;
        arc(p,'#faffea',4.2,cx-wr,11,cx,26+26*f,cx+wr*.86,7);
        arc(p,'#b5ece2ce',4,cx-wr*1.3,14,cx-18,29+26*f,cx+wr,14);
        arc(p,'#f5f3c8',2.7,cx-41,14,cx,19+13*f,cx+22,7);
        for(let j=0;j<12;j++){
          const id=61*i+j;
          const age=frac(f*2+a(id)*.54+a(17*i)*.23);
          const qx=x-(32+91*a(id+67))*age+6+21*a(131+id);
          const qy=(22+43*a(id+115))*mag*4*age*(1-age);
          const dotr=1.14+3.36*a(id+272);
          const wet=clamp((o.bladeY+42)*.041);
          p.globalAlpha=.87*sqrt(1-age)*wet;
          spot(p,qx,9-qy,dotr,dotr*1.6,j%2?'#fffccd':'#dcfff6',age-.66);
          if(j%4===1&&wet>.14){
            arc(p,'#fffde8',2.25+dotr*.32,x+3,8,qx+16,-qy*.9,qx,9-qy*.83);
          }
        }
      }
      p.globalAlpha=1;
    }
    function race(v){
      const s=v.length/2172;
      crew(v);
      p.save();
      p.translate(v.x,v.y);p.scale(s,s);
      reflection(v);
      const rock=.00285*sin(v.phase*TAU+.38);
      p.save();p.translate(1100,0);p.rotate(rock);p.translate(-1100,0);
      p.drawImage(v.canvas,-trim,-high,2400,v.canvas.height/v.scale);
      p.restore();hullWake(v);p.restore();
    }
    function river(t){
      const depth=h-bank;
      const count=clamp(floor(w/2.46),148,732);
      // The near current travels faster, in counterpoint to the tracking view.
      for(let j=0;j<count;j++){
        const f=a(j*4),arg=t*(1.4+a(j*4+1)*1.8)+j*3.866;
        const x=w*frac(a(j*4+2)-stroke*(.019+.07*f));
        if(f>.57&&x<w*(tall?.55:.29)&&(f-.57)>.86*(x/w))continue;
        const y=bank+(h-bank)*(.019+.98*f)+.003*h*cos(arg*1.56);
        const len=(.22+f)*u*(8+53*a(j*4+3));
        p.globalAlpha=(.129+.113*sin(arg))*(1+.39*speed);
        const c=j%7===0?'#145e56':j%2?'#fff3a1':'#e7ffe1';
        arc(p,c,(.58+f*.93)*u,x-len,y,x,y+u*2*sin(j*16),x+len,y+u*sin(arg));
      }
      for(let i=0;i<172;i++){
        const f=a(31*i+717);
        const x=glint+u*((40+138*f)*(a(i+109)*1.9-1)+23*sin(i+t*1.33)+49*f);
        if(x<0||x>w||f>.43&&(x<w*.279))continue;
        const y=bank+depth*f*.98+u*sin(i+t)*5;
        const glowPhase=sin(1.3*i+t*(1.91+3*a(i)));
        const len=u*(4+f*18)*(1+glowPhase*.78);
        p.globalAlpha=.42*(1+glowPhase);
        spot(p,x,y,len,1.42*u,'#fffac4',sin(i*17)*.053);
        if(i%5===0)glow(p,flare,x,y,37*u,12*u,.94);
      }
      p.globalAlpha=1;
    }
    // In the near field a red dragonfly banks over the lotus flowers.
    function dragonfly(x,y,size,angle,beat){
      p.save();p.translate(x,y);p.rotate(angle);p.scale(size,size);
      draw(p,'M-35 3 Q-22 1 -7 -1 L4 -2 Q13 -5 16 1 L8 4 Q-13 2 -35 5Z','#be4322','#572d19',.91);
      for(let j=0;j<7;j++)line(p,'#ee9c45',1.23,-30+j*5,3.7-j*.46,-31+j*5,4.8-j*.42);
      for(let i=-1;i<=1;i+=2){
        p.save();p.translate(5,0);p.scale(1,.42+.38*beat*i);
        p.rotate(.05*i*beat);
        draw(p,'M0 1 Q-25 -48 -43 -40 Q-55 -37 -31 -21 Q-16 -17 0 1 M3 0 Q0 -25 -17 -45 Q-35 -54 -20 -26 Q-12 -12 3 0',i>0?'#fffacf88':'#c5eac364','#65452eaa',1.12);
        draw(p,'M-1 0 L-38 -35 M3 0 L-16 -38 M-7 -11L-26 -28',null,'#9f744da2',1);
        p.restore();
      }
      spot(p,13,0,4,4,'#4c2b1d');spot(p,14,0,2.2,2.2,'#8e421c');
      spot(p,14,-1.5,.92,.91,'#fce598');
      draw(p,'M8 3L10 6L6 8 M5 3L5 8L1 8',null,'#543028',.88);
      p.restore();
    }
    function nearField(){
      const x=w*(.128+.079*sin(.92*t-.36)+.033*sin(t*1.85+1.5));
      const y=h*((tall?.758:.732)+.022*cos(t*1.87)+.021*cos(t*3.18));
      dragonfly(x,y,(tall?.93:.75)*u,-.13+.15*sin(t*3.33),sin(t*62));
    }


    function echo(e){
      const age=t-e.time;
      if(age<0||age>1.43)return;
      const x=w*e.x,y=h*e.y,wet=y>bank;
      const scale=u*(.71+.48*e.velocity);
      p.save();p.translate(x,y);p.scale(scale,scale);
      glow(p,flare,0,0,76,wet?27:56,.91*(1-ease(age*2.71)));
      if(wet){
        for(let i=0;i<3;i++){
          const q=age-.13*i;
          if(q<0||q>1)continue;
          const a=106*sqrt(q)+5;
          p.globalAlpha=(1-q)**2;
          p.beginPath();p.ellipse(-q*56,0,a,a*.25,.015,.07+i*.7,TAU-.14+i*.7);
          tone(p,null,'#fffaba',2.46);
        }
      }
      for(let j=0;j<16;j++){
        const n=e.id*47+j,dir=TAU*a(n);
        const f=age/(.43+.66*a(n+116));
        if(f>=1)continue;
        const size=a(n+37)*2.24+1;
        const dx=cos(dir)*f*(33+98*a(n+5))-24*f*f;
        const dy=wet?-(21+86*a(n+7))*4*f*(1-f):sin(dir)*f*76+48*f*f;
        p.globalAlpha=(1-f)**.88;
        if(wet){
          spot(p,dx,dy,size*.7,size*1.81,j%2?'#fcffdd':'#d6fff1',.42*cos(dir)*(f-.5));
        }else{
          arc(p,'#fff7ba',1.9,dx*.72,dy*.85,dx*.85,dy*.88,dx,dy);
          spot(p,dx,dy,size,size*.78,'#fff8c5');
        }
      }
      p.restore();
    }
    function press({x,y,index,velocity,time}){
      if(cheers.length>5)cheers.shift();
      cheers.push({x,y,index,velocity,time,id:flair++});
      surge=min(1.29,surge+.44+.79*velocity);
      hurry=min(1,hurry+.57+.43*velocity);
      hit=time;
    }
    function drawFrame({time,dt,still,energy,pointer}){
      t=still?0:time;
      if(still){
        surge=hurry=speed=lead=stroke=follow=0;hit=-10;cheers.length=0;
      }else{
        speed+=(hurry-speed)*(1-exp(-dt*9.7));
        follow+=((pointer.active?pointer.x-.5:0)-follow)*(1-exp(-dt*3.2));
        hurry*=exp(-dt*1.4);
        // The visible surge outlasts the impulse. With a sustained beat
        // the red bow can pass the blue one and stay in the lead.
        const room=1-clamp(lead/.154);
        lead=max(0,lead+surge*dt*.268*room-lead*dt*.156);
        surge*=exp(-dt*3.33);
        stroke+=dt*(.817+.67*speed+.096*energy);
      }
      const swell=sin(.311*t);
      offset=(w-land.naturalWidth*k)*(.5+.145*sin(.15*t)+.13*follow);
      glint=offset+k*(tall?181:186);
      p.lineCap=p.lineJoin='round';
      p.drawImage(land,offset,viewY,land.naturalWidth*k,land.naturalHeight*k);
      glow(p,sun,glint,viewY+k*(tall?170:57),146*k,127*k,.16+.065*sin(t*1.33));
      river(t);
      red.cycle=stroke+.083;red.phase=frac(red.cycle);
      blue.cycle=.836*t-.045*sin(t*.68)+.457;blue.phase=frac(blue.cycle);
      const edge=tall?.902:.802;
      const redBow=w*(edge+lead*(tall?.426:1)-.029*sin(.46*t)+.009*sin(.263*t)+.003*sin(red.phase*TAU));
      const blueBow=w*((tall?.778:.748)+.116*sin(.333*t+.09)-.046*sin(.57*t-1.4)+.004*cos(blue.phase*TAU));
      red.x=redBow-red.length;blue.x=blueBow-blue.length;
      red.y=max(h*(tall?.636:.634),bank+h*.181)+u*(2.23*sin(red.phase*TAU)+4.8*swell);
      blue.y=max(h*(tall?.51:.485),bank+h*.081)+u*(1.85*sin(blue.phase*TAU)+3.3*cos(.25*t));
      race(blue);race(red);
      nearField();
      for(let j=cheers.length-1;j>=0;j--){
        if(t-cheers[j].time>1.45)cheers.splice(j,1);
        else echo(cheers[j]);
      }
    }
    function destroy(){
      for(const v of [red,blue]){v.canvas.width=0;v.canvas.height=0;v.paddles.length=0}
      cheers.length=0;marks.clear();
    }
    return {resize,draw:drawFrame,press,destroy};
  };
  window.GuoyueScenes[key].assets=ratio=>[shore(ratio),redName,blueName];
})();
