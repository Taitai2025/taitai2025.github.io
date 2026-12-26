/* 烟雨水巷 • The arch, ferryman, spring swallows and red carp.
   Two original painted views. All moving marks use coordinates in the
   appropriate landscape, the boat, or the surface of the water. */
(() => {
  'use strict';
  const { sin, cos, PI, abs, min, max, sqrt, exp, floor } = Math;
  const TAU=2*PI, clamp=(x,lo=0,hi=1)=>max(lo,min(hi,x)), fract=x=>x-floor(x);
  const smooth=x=>(x=clamp(x))*x*(3-2*x);
  const riverName=r=>r<.95?'rain-river-tall.webp':'rain-river.webp';
  const skiffName='rain-skiff.webp';
  const key='rain';
  (window.GuoyueScenes ||= {})[key] = ({ctx:p,asset}) => {
    let w,h,u,r,dpr,tall,river,bgX,bgY,k,waterY,length,boatY,cold;
    let t=0,wind=0,power=0,counter=0,seed=62608;
    const rand=()=>((seed=Math.imul(1664525,seed)+1013904223>>>0)/4294967296);
    const seq=Array.from({length:2048},rand),a=i=>seq[i&2047];
    const hull=asset(skiffName),off=document.createElement('canvas');
    const b=off.getContext('2d'),paths=new Map(),touches=[];
    const silk=document.createElement('canvas');silk.width=silk.height=149;
    const sg=silk.getContext('2d'),tex=sg.createImageData(149,149);
    for(let j=0;j<149*149;j++){
      const bright=a(j*53)>.47;
      tex.data[4*j]=bright?228:33;tex.data[4*j+1]=bright?222:37;tex.data[4*j+2]=bright?194:39;
      tex.data[4*j+3]=4+floor(42*a(j*41))+(j%3===1?6:0);
    }
    sg.putImageData(tex,0,0);
    const pat=b.createPattern(silk,'repeat');
    const path=d=>{
      if (!paths.has(d)) paths.set(d,new Path2D(d));
      return paths.get(d);
    };
    const paint=(g,d,fill,line,width=1)=>{
      if(typeof d==='string') d=path(d);
      if(fill){g.fillStyle=fill;g.fill(d)}
      if(line){g.lineWidth=width;g.strokeStyle=line;g.stroke(d)}
    };
    const line=(g,c,width,x1,y1,x2,y2)=>{
      g.beginPath();g.moveTo(x1,y1);g.lineTo(x2,y2);g.lineWidth=width;g.strokeStyle=c;g.stroke();
    };
    const dot=(g,x,y,rx,ry,fill,angle=0)=>{
      g.beginPath();g.ellipse(x,y,rx,ry,angle,0,TAU);g.fillStyle=fill;g.fill();
    };
    const stroke=(g,c,sw)=>{g.lineWidth=sw;g.strokeStyle=c;g.stroke()};
    const wash=(g,x1,y1,x2,y2,...colors)=>{
      const m=g.createLinearGradient(x1,y1,x2,y2);
      colors.forEach((c,i)=>m.addColorStop(i/(colors.length-1),c));
      return m;
    };
    // Small, reusable brush daubs for reflected light and the banks of fog.
    function brush(c,mist=false) {
      const m=document.createElement('canvas');
      m.width=mist?512:126;m.height=mist?100:126;
      const g=m.getContext('2d');
      g.translate(m.width*.5,m.height*.5);
      g.scale(m.width*.5,m.height*.5);
      const grad=g.createRadialGradient(0,0,0,0,0,1);
      grad.addColorStop(0,c+'ff');grad.addColorStop(.25,c+'ae');
      grad.addColorStop(.67,c+'32');grad.addColorStop(1,c+'00');
      g.fillStyle=grad;
      if(mist) {
        for(let j=0;j<160;j++){
          const offset=(rand()-.5)*1.7;
          g.save();g.translate(offset,(rand()-.5)*.76+sin(offset*6)*.12);
          g.scale(.08+rand()*.3,.1+rand()*.52);g.globalAlpha=.09*(1-abs(offset));
          g.fillRect(-1,-1,2,2);g.restore();
        }
      }else g.fillRect(-1,-1,2,2);
      return m;
    }
    const mist=brush('#eff5f4',true),warm=brush('#ffcb68'),spark=brush('#fff3da'),cool=brush('#243f47');
    function glow(g,im,x,y,rx,ry,alpha){
      const opacity=g.globalAlpha;g.globalAlpha*=clamp(alpha);
      g.drawImage(im,x-rx,y-ry,2*rx,2*ry);g.globalAlpha=opacity;
    }
    function resize(width,height,scale){
      w=width;h=height;dpr=scale||1;r=w/h;tall=r<.95;
      river=asset(riverName(r));
      const iw=river.naturalWidth,ih=river.naturalHeight;
      k=max(w/iw,h/ih);
      bgX=(w-k*iw)*.5;
      bgY=(h-k*ih)*(tall?.48:.415);
      u=max(.35,min(w/880,h/808));
      waterY=bgY+k*(tall?882:517);
      length=min(h*.71,w*(tall?.83:.53),max(w*.385,h*.541));
      boatY=max(h*(tall?.643:.662),waterY+.093*h);
      const scaleB=min(1.08,length*dpr/2172*(dpr>1.21?1.11:1.79));
      off.width=Math.ceil(2512*scaleB);off.height=Math.ceil(710*scaleB);
      cold=wash(p,0,0,0,h,'#c6ddeb2c','#b8d9f028','#90c4df24','#2a678355','#0a3a5399');
    }
    const X=x=>bgX+k*x,Y=y=>bgY+k*y;

    // The traveller is behind the stone parapet. Its silhouetted upper edge
    // is traced in each painting separately, including the capstones.
    const railWide='M577 352 L582 351 L582 349 L589 347 L591 348 L669 318 L669 311 L677 309 L678 314 L751 287 L751 280 L760 279 L761 285 Q821 274 879 279 L879 273 L888 273 L889 280 L967 307 L967 300 L975 302 L976 311 L1065 345 L1065 341 L1072 342 L1073 348 L1110 364 V440 H577Z';
    const railTall='M308 779 L316 775 L316 768 L321 767 L322 772 L365 750 L365 739 L371 738 L371 747 L414 726 L414 719 L420 718 L422 724 Q450 719 488 721 L488 717 L493 717 L493 723 L540 745 L540 739 L546 740 L546 748 L602 777 L602 770 L607 771 L608 779 L632 787 V838 H308Z';
    function crossing(t){
      const f=fract(t/27+.394);
      if(f<=.005||f>=.995)return;
      const x=tall?607-289*f:1068-478*f;
      const amp=tall?.67:1;
      const dy=tall?x-458:x-821;
      const y=tall?722+.00147*dy*dy+.15*max(0,abs(dy)-47)
        :279+.00079*dy*dy+.161*max(0,abs(dy)-63);
      const pace=TAU*t*.835;
      p.save();p.translate(bgX,bgY);p.scale(k,k);
      p.save();p.translate(x,y+15*amp);p.scale(amp,amp);
      p.globalAlpha=.89*smooth(f*9)*smooth((1-f)*9);
      p.translate(0,-abs(sin(pace))*.94);
      for(const s of [-1,1]) {
        const foot=sin(pace)*s*5;
        line(p,'#1c383b',3.8,0,-14,foot,3);
      }
      paint(p,'M-4 -39 Q-9 -38 -8 -26 L-11 -12 L-14 -2 Q3 2 14 0 Q9 -6 7 -22 L6 -34 Q5 -39 2 -40Z',
        wash(p,-12,0,10,0,'#719498','#26505d','#243843'),'#30414a',.8);
      paint(p,'M-4 -39 Q-2 -34 -6 -25 L-10 -8 M4 -36 Q4 -18 10 -4',null,'#a9b5a5',.9);
      line(p,'#949d90',1.8,-6,-24,6,-23);
      dot(p,-1,-42,4.2,5.5,'#e3b48e');
      paint(p,'M-5 -43L-6 -41L-4 -40 M-3 -39L-4 -39 M-4 -43L-2.6 -43',null,'#64362e',.45);
      paint(p,'M-6 -36L-3 -34L3 -27 M-5 -36L-3 -32L-4 -30',null,'#efe8d8',.68);
      paint(p,'M-5 -45 Q-4 -52 3 -48 Q7 -47 5 -38 L2 -37 L0 -42 Z','#232929');
      line(p,'#c68352',.85,3.5,-46,6,-49);
      paint(p,'M-1 -36Q1 -32 4 -34M-4 -23L-7 -12M-2 -22L-2 -13 M1 -22L4 -14',null,'#abbbab',.65);
      dot(p,3.8,-48.1,2.4,2.4,'#21262a');
      paint(p,'M2 -35 Q-1 -32 -8 -34 L-11 -30 Q-12 -25 -6 -23 L5 -30Z','#30525a','#1e3845',.7);
      dot(p,-10,-34,1.6,1.7,'#eed0a4');
      p.translate(-10,-34);p.rotate(-.05+.063*sin(pace*.5));
      line(p,'#614738',1.27,0,5,0,-35);
      paint(p,'M-23 -20 Q-18 -27 0 -32 Q16 -29 24 -20 Q-2 -24 -23 -20Z',
        wash(p,-22,-24,25,-27,'#d88a3e','#fcce6b','#a25a2e'),'#7a4933',.7);
      paint(p,'M-22 -20 Q3 -23.5 24 -20 Q7 -15 -22 -20Z','#77422e');
      for(let j=-4;j<=4;j++) line(p,'#834b3366',.62,0,-31,5.15*j,-20);
      line(p,'#ffe5b9',.78,-19,-21,1,-22.2);
      p.restore();
      p.clip(path(tall?railTall:railWide));
      p.drawImage(river,0,0);
      p.restore();
    }
    function swallow(x,y,s,rot,beat){
      p.save();p.translate(x,y);p.rotate(rot);p.scale(s,s);
      p.globalAlpha=.76;
      p.beginPath();
      p.moveTo(-2,.7);
      p.bezierCurveTo(-6,-1,-7,beat*3,-12,-5+beat*14);
      p.quadraticCurveTo(-4,beat*4-4,1,-1);
      p.quadraticCurveTo(4,-3.4,7,-.9);
      p.lineTo(9,-.4);p.lineTo(5,.3);
      p.quadraticCurveTo(-1,1.3,-8,3.4);
      p.lineTo(-6,.6);
      p.lineTo(-11,-1.2);p.closePath();p.fillStyle='#254048';p.fill();
      p.beginPath();p.moveTo(.2,0);
      p.quadraticCurveTo(5,beat*10-3,10,beat*14-3);
      p.quadraticCurveTo(1,beat*6,-4,.4);
      p.fillStyle='#152d35';p.fill();
      dot(p,4,.5,2.1,.64,'#eee4d0');dot(p,5.9,.1,1,.66,'#a74e35');
      p.restore();
    }
    function swallows(t){
      const q=fract(t/19+.455);
      if(q>.746)return;
      for(let i=0;i<3;i++){
        const f=q-.017*i+.0025*sin(t*3.8+i);
        const x=w*(f*1.75-.16),y=h*((tall?.313:.212)+.058*sin(9*f+1.35)+.034*sin(17*f-.65*i)+i*.015);
        const angle=.09*sin(5*f)+.14*cos(9*f)+.16*cos(17*f-.65*i);
        swallow(x,y,(1.18-i*.17)*u,angle,(-.57+sin(t*(22.1+i)+i*1.69)*(.55+.41*cos(t*2.1+i)))*.75);
      }
    }
    const lanterns=[
      [[1363,246,26],[1172,372,19],[1078,423,11],[1500,215,56],[1295,395,39],[310,417,28],[101,459,19]],
      [[760,730,14],[671,761,13],[621,799,9],[843,704,34],[722,801,21],[160,805,16]]
    ];
    function atmosphere(t){
      const hh=h*.12;
      for(let j=0;j<5;j++){
        const x=w*(fract(.17+j*.21+t*.008)-.12);
        glow(p,mist,x,h*(tall?.315:.186)+.044*h*sin(j*17+t*.09),w*.42,hh,.48);
        glow(p,mist,x+.11*w,waterY-.07*h+sin(t*.14+6.9*j)*.06*h,w*.41,hh*.73,.38);
      }
      glow(p,mist,X(tall?455:810)+.04*w*sin(t*.145),waterY-.019*h,w*.31,h*.069,.62);
      lanterns[+tall].forEach(([x,y,radius],i)=>{
        const s=k*radius;
        glow(p,warm,X(x),Y(y),2.75*s,2.98*s,.24+.08*sin(t*1.8+i)+.023*cos(t*6.7-i)+power*.15);
        glow(p,spark,X(x),Y(y),.81*s,s*1.27,.285+.068*sin(t*3.2+i));
      });
    }


    // Sculling oar. The thole pin is fixed to the gunwale. The rower's
    // two hands, sleeves and blade follow the same rotating spar.
    function boatman(phase){
      const pull=sin(phase),lift=cos(phase);
      const angle=.17*pull-.107;
      const lockX=211,lockY=515;
      const handleX=343+58*pull,handleY=357+19*lift-13*pull;
      const dx=handleX-lockX,dy=lockY-handleY;
      const surface=lockX-dx*129/dy;
      const indigo='#20323c';
      const pen=(d,c,outline,width)=>paint(b,d,c,outline,width);
      dot(b,427,508,209,17,'#232a2e8c',.015);
      pen('M233 478 L278 470 L298 500 L239 496 Q223 494 233 478Z','#765542',indigo,3);
      pen('M238 471 Q259 470 296 485 L319 498 Q282 508 232 495 Q214 490 222 485Z','#222b30','#282c2e',3);
      pen('M222 488 Q247 499 306 496',null,'#ae9a7d',3);
      pen('M289 434 Q302 367 339 363 L473 407 L546 488 L460 500 L356 428 L328 493 L274 486Z','#233037','#22292d',4);
      pen('M254 475 Q269 421 318 374 Q339 355 383 373 L501 414 Q566 447 566 495 Q510 520 445 488 L359 426 L314 487 L307 501 L245 490Z',
        wash(b,361,363,357,503,'#59666b','#344753','#1c2d39'),'#243039',3);
      pen('M331 367 Q310 399 304 425 L291 421 Q312 391 331 367 M356 380 Q391 398 464 415 L388 407Z','#a3b1ae72');
      pen('M293 462 L345 422 L338 446 M348 407 L409 465 L365 436 L354 414 M405 409 Q453 420 465 458 L450 451Z','#16253296');
      pen('M286 445 L323 412 M342 393 Q361 411 377 417 M359 432 L402 455 M278 462 L251 479 M410 441 L464 466',null,'#172833',2.8);
      pen('M277 472 Q297 478 320 480 M259 486 L311 495',null,'#818c85',3);
      b.save();b.translate(521,415);b.rotate(angle);b.translate(-521,-415);
      // Torso, scarf, weatherproof reed cape and a conical hat.
      pen('M449 255 Q432 201 491 191 Q550 192 565 242 C580 279 550 306 563 357 L600 485 L620 501 Q596 518 502 494 L421 444 L449 381 Q430 304 449 255Z',
        wash(b,426,342,563,302,'#768084','#374b55','#243640','#16262c'),indigo,3);
      pen('M476 215 Q524 285 485 368 L463 379 L454 289Z','#8190916b');
      pen('M521 293 L499 365 L546 310 L519 379 L463 408 L541 377 Q565 377 565 354Z','#111c2691');
      pen('M451 367 L467 399 L434 425 L480 399 L526 406 L555 381 L573 417 Q507 406 436 444 L407 421 L445 392 L445 362Z','#202d34');
      pen('M475 383 L443 408 L516 395 L463 422 M509 365 Q538 352 546 332 M506 438 L570 407 M500 447 L569 424',null,'#acb19f6d',3);
      pen('M443 381 L565 352 L570 378 Q521 400 439 400Z','#704e34','#303131',3);
      pen('M447 386 L551 360 M484 390 L560 368',null,'#ba9162',3);
      pen('M463 220 L462 167 L510 138 L510 214 L487 229Z','#8e5c43','#3b3030',3);
      pen('M417 138 Q415 155 423 164 L409 180 L423 183 L420 190 L425 194 L423 200 L434 208 Q496 208 501 143Z',
        wash(b,419,190,488,154,'#deb288','#b17956','#704331'),'#433630',3.2);
      pen('M426 156 Q437 151 447 163 L435 160 L424 160 M425 165 Q430 170 442 166 Q437 170 427 171 M418 180 L431 177 L426 182Z','#49352b');
      pen('M418 185 Q433 182 450 190 L442 191 L429 187 L421 189 M429 200 Q443 209 462 192 L465 176 L474 177 Q468 208 439 222 L431 213 L432 219 Z','#433c36');
      pen('M444 147 Q474 159 463 184 L476 175 Q486 167 491 176 Q524 178 519 138Z','#252a29');
      dot(b,478,169,8,13,'#a87252',.18);
      line(b,'#6c4434',2.5,473,167,482,163);
      pen('M504 183 L487 191 L538 205 Q588 227 599 302 L626 378 L574 354 L578 362 L523 327 L475 234 L469 196Z',
        wash(b,475,200,602,329,'#b49a6b','#716144','#453d34'),'#40372c',3);
      for(let j=0;j<30;j++){
        const m=a(j),n=a(j+38);
        const x=473+m*56,y=186+n*16,endx=527+92*m,endy=304+62*m+n*16;
        b.beginPath();b.moveTo(x,y);b.bezierCurveTo(x+47,y+22,endx-8,endy-25,endx,endy);
        stroke(b,['#3c3630ad','#cfb27b','#ad8b59','#594d35'][j%4],1.5+a(j+133)*2.6);
      }
      pen('M405 141 L545 141 L547 147 L452 153 L409 145Z','#4c402e');
      pen('M344 146 Q399 125 454 68 Q468 56 479 64 Q540 90 627 110 C554 137 425 159 344 146Z',
        wash(b,455,60,473,148,'#8b6337','#debc7d','#be9963','#745432'),'#513f2e',3.2);
      for(let j=0;j<33;j++){
        const x=351+j*8.48;
        const y=148-.123*(x-351)-.00054*(x-499)**2+9;
        line(b,j%3===0?'#6446269c':'#fff1bc6d',2,469+(x-468)*.045,66,x,y);
      }
      pen('M346 145 Q460 153 626 110 M386 129 Q508 135 593 105 M421 107 Q457 116 562 96 M459 75 Q480 81 504 75',null,'#583e25b3',2.8);
      pen('M344 146 Q492 151 625 110',null,'#d6bb8b',4);
      pen('M401 143 Q444 248 496 142',null,'#594634',3.6);
      line(b,'#3c352b',4,464,65,473,62);
      b.restore();
      const sx=521-43*cos(angle)+176*sin(angle),sy=415-176*cos(angle)-43*sin(angle);
      const elbowX=(sx+handleX)*.5+8+pull*14,elbowY=max(sy+68,handleY-18)+pull*18;
      b.beginPath();b.moveTo(sx+8,sy-45);b.bezierCurveTo(sx-50,sy-33,sx-59,sy+25,elbowX-29,elbowY-41);
      b.quadraticCurveTo(elbowX-60,elbowY+21,elbowX-5,elbowY+47);
      b.quadraticCurveTo(sx+14,sy+75,sx+37,sy+28);b.quadraticCurveTo(sx+54,sy-20,sx+8,sy-45);b.closePath();
      b.fillStyle=wash(b,sx-18,sy-41,sx+68,sy+106,'#8a9590','#455d67','#213845','#142b36');b.fill();
      stroke(b,indigo,3.3);
      for(let j=0;j<5;j++){
        const x=elbowX+28-j*8,y=elbowY+27-j*9;
        b.beginPath();b.moveTo(x-13,y-12);b.quadraticCurveTo(x+23,y-18,x+26,y-36);
        stroke(b,j%2?'#acb5a981':'#182e3a99',3.8);
      }
      // Blade, its two beveled edges and rope lashing.
      b.save();b.beginPath();b.rect(-360,-60,1300,746);b.clip();
      const unit=Math.hypot(dx,dy);
      b.translate(lockX,lockY);b.rotate(Math.atan2(-dy,dx));
      b.fillStyle=wash(b,0,-9,0,11,'#3b2b28','#b9844c','#6e4631','#312a27');
      b.fillRect(-1.63*unit,-9,2.86*unit,18);
      pen('M-115 -8 C-162 -11 -196 -29 -230 -26 L-411 -17 L-411 21 L-218 27 Q-160 26 -115 8Z',
        wash(b,0,-24,0,24,'#d1ab74','#765035','#493328'),'#44372b',3);
      pen('M-127 0 L-405 -4 M-270 -14 L-359 -12 M6 -7 L185 -7',null,'#dbc39a',2.3);
      for(let j=0;j<4;j++)line(b,'#d1ac77',3.6,-5+j*4,-12,-11+j*4,12);
      b.restore();
      const wristX=handleX+.08*dx,wristY=handleY-.08*dy;
      dot(b,handleX+5,handleY-3,22,14,'#b67f5c',-.77);
      line(b,'#714532',3,handleX+4,handleY-4,handleX+16,handleY+9);
      line(b,'#714532',3,handleX-3,handleY+2,handleX+8,handleY+15);
      b.beginPath();b.moveTo(elbowX+25,elbowY+11);b.quadraticCurveTo(elbowX,elbowY-23,wristX-2,wristY-22);
      b.lineTo(wristX-6,wristY+21);b.bezierCurveTo(wristX+20,wristY+22,elbowX+7,elbowY+61,elbowX+25,elbowY+11);
      b.fillStyle=wash(b,wristX,wristY-18,wristX+4,wristY+33,'#68787a','#2e4854','#152934');b.fill();
      stroke(b,'#20333b',3);
      line(b,'#a5a590',6,wristX+3,wristY-21,wristX-1,wristY+20);
      line(b,'#a3926e',2,wristX+5,wristY-18,wristX+2,wristY+19);
      for(let j=0;j<5;j++){
        b.beginPath();b.moveTo(sx-14+j*6,sy-26);b.quadraticCurveTo(sx+17-j*7,sy-9,sx+8-j*8,sy+15+j*8);
        stroke(b,j%2?'#19323f66':'#bbb6a651',1.78);
      }
      for(let j=0;j<4;j++){
        line(b,'#b5ab954f',2,elbowX-17+j*7,elbowY+3,elbowX-30+j*7,elbowY+17);
      }
      line(b,'#b5b3a599',3,wristX+17,wristY-18,elbowX-3,elbowY+4);
      return surface;
    }


    function ring(x,y,rx,ry,color,width,phase=0){
      if(rx<=0||ry<=0)return;
      p.beginPath();p.ellipse(x,y,rx,ry,0,phase+.05,phase+2.9);
      p.moveTo(x+rx*cos(phase+3.39),y+ry*sin(phase+3.39));
      p.ellipse(x,y,rx,ry,0,phase+3.39,phase+6.06);
      stroke(p,color,width);
    }
    function bladeWake(x,y,s,t){
      const phase=t/4.76+.06;
      for(let i=0;i<4;i++){
        const f=fract(phase+i*.281);
        p.globalAlpha=sin(PI*f)*.76;
        const cx=x-s*(f*290-66);
        ring(cx,y+f*33*s,(52+f*191)*s,(14+f*29)*s,'#eff9f8',max(.46,4*s),f*1.2);
        ring(cx,y+f*37*s,(52+f*182)*s,(16+f*23)*s,'#20445188',max(.42,3.9*s),f*1.2);
      }
      p.globalAlpha=1;
    }
    function skiff(t,energy){
      const phase=t*TAU/4.76+.47;
      const sway=sin(t*.134-.17)*.79+.21*sin(t*.29+.32);
      const center=w*(.505+min(.129,(1-length/w)*.36)*sway)+wind*length*.017;
      const y=boatY+h*.0084*sin(t*.278)+u*(1.53*sin(t*1.78)+.46*cos(phase));
      const s=length/2172*(1+.024*sin(t*.284)),left=center-s*1086;
      const bs=off.width/2512;
      b.setTransform(1,0,0,1,0,0);b.clearRect(0,0,off.width,off.height);
      b.setTransform(bs,0,0,bs,311*bs,0);
      b.lineCap=b.lineJoin='round';
      b.drawImage(hull,0,0);
      const blade=boatman(phase);
      if(pat){
        b.save();b.globalCompositeOperation='source-atop';b.setTransform(1,0,0,1,0,0);
        b.fillStyle=pat;b.fillRect(0,0,1013*bs,530*bs);b.restore();
      }
      for(let j=0;j<3;j++)
        glow(b,warm,872+j*242,461,195,134,.18+.04*sin(t*4+j)+energy*.13);
      // Vermilion cord at the umbrella, and beads of water on the awning.
      const bx=1588+12*sin(t*2.8)-wind*15;
      b.beginPath();b.moveTo(1581,216);b.quadraticCurveTo(1584,249,bx,274);
      stroke(b,'#9e3026',3.5);
      dot(b,bx,274,4.5,8,'#9b3628');
      for(let i=0;i<4;i++){
        const f=fract(t*.89+a(i));
        const x=730+i*248;
        if(f<.43)dot(b,x,403+f*f*714,3.9,4+f*14,'#fff9d6d5',.15);
      }
      p.save();p.translate(left,y);
      p.rotate(.0027*sin(phase+.71)+.0016*cos(t*2.46));
      p.scale(s,s);
      glow(p,cool,1088,0,1234,97,.93);
      // Reflection is painted in broken reversed rows; the hull itself is rigid.
      const bl=off.width/bs;
      const step=max(5,1.58/s);
      for(let dy=0,j=0;dy<660;dy+=step,j++){
        const v=dy/660;
        const bend=(5+v*50)*(sin(j*1.64+t*2.32)*.71+sin(j*.67-t*2.43)*.53+sin(v*35-t*1.97));
        const depth=clamp(641-dy-(7+18*v)*sin(v*105+1.7*t),0,674);
        p.globalAlpha=(.41+.2*cos(j+t*2.6))*((1-v)**.49)*(.87+.13*a(j));
        p.drawImage(off,0,depth*bs,off.width,step*bs,-311+bend,dy*.8,bl,step*(.7+.28*a(j+232)));
      }
      p.globalAlpha=1;
      // A fine broken, tapering wake wraps around each end of the skiff.
      for(let side=-1;side<2;side+=2){
        for(let j=0;j<10;j++){
          const f=fract(t*.16+j*.1);
          const start=1078+side*(660+f*58+j*12),v=2+f*72+6*sin(t*1.67+j);
          p.globalAlpha=(1-f)*(.23+.26*sin(j*.47)**2);
          p.beginPath();p.moveTo(start,-8+v);
          p.bezierCurveTo(start+side*(69+101*a(j)),10+v,start+side*131,18+v,start+side*(235+179*a(j+29)+f*181),v*(.72+1.2*a(j+73)));
          stroke(p,j%4===0?'#21404db3':'#f5f9eced',(1-f)*5.8+1);
        }
      }
      p.globalAlpha=1;
      const z=645;
      p.drawImage(off,0,0,off.width,z*bs,-311,-z,bl,z);
      for(let j=0;j<85;j++){
        const f=fract(.153*t+a(j+160));
        const x=218+1736*a(j),y=sin(t*3.35+j)*4.3+f*16-4;
        p.globalAlpha=.71*sin(f*PI);
        dot(p,x,y,14+a(j+82)*42,1.8+a(j+536)*2.1,j%3?'#eff2df':'#88a49f',sin(j)*.036);
      }
      p.globalAlpha=1;
      p.restore();
      bladeWake(left+blade*s,y,s,t);
    }
    // Horizontal brushwork animates the painted window and sky reflections.
    function sheen(t) {
      const depth=h-waterY;
      const count=clamp(floor(w/3.8),100,490);
      p.save();
      for(let i=0;i<count;i++){
        const x=a(i*3)*w;
        const v=a(i*3+1);
        if(v<.34*(abs(x/w-.5)*2)**2)continue;
        const speed=1.16+a(i+821);
        const arg=t*speed+i*4.71;
        const x2=x+(5+9*v)*u*sin(arg*.67);
        const y=waterY+depth*(v+.014)+sin(arg*.77)*3*u;
        const l=(8+43*a(i*3+2))*(.28+.8*v)*(.68+.29*sin(arg))*u;
        p.globalAlpha=.155+.134*sin(arg);
        dot(p,x2,y,l,max(.28,(.32+1.3*v)*u),i%5?'#f0fcff':'#2a5262',sin(i)*.029);
      }
      const spots=lanterns[+tall];
      for(let i=0;i<110;i++){
        const spot=spots[i%spots.length];
        const v=a(i+736),s=spot[2]*k;
        const x=X(spot[0])+(a(1129+i)-.5)*s*(.75+1.4*v)+sin(i*3+t*2.1)*6*u;
        const y=waterY+depth*(.15+.68*v)+u*sin(i+t*2.8)*3;
        p.globalAlpha=(.24+.2*cos(t*2+i))*(1-v*.44);
        dot(p,x,y,s*(.1+.36*a(i+624)),u*(.53+1.7*v),i%6?'#ffe190':'#ff8061');
      }
      p.restore();
    }
    function drizzle(t){
      const n=clamp(floor(w*h/2350),154,676);
      const slant=.204+.047*sin(t*.82)+wind*.089;
      const rates=[.37,.61,.94];
      p.save();
      for(let j=0;j<3;j++){
        p.beginPath();
        for(let i=0;i<n;i++){
          if(i%3!==j) continue;
          const f=fract(a(i)+t*rates[j]*(.83+.26*a(i+656)));
          const y=f*(h+56)-32;
          const x=(a(i+1327)*(w+h*.32)-slant*y);
          const span=(1+j*.53)*(4+9*a(i+446))*u;
          p.moveTo(x,y);p.lineTo(x-span*slant,y+span);
        }
        stroke(p,['#26475326','#f4fbff66','#f6ffff82'][j],max(.43,(.46+j*.16)*u));
      }
      const rings=clamp(floor(w*h/8650),72,193);
      for(let j=0;j<6;j++){
        p.beginPath();
        for(let i=0;i<rings;i++){
          const v=a(6*i+4);
          const age=t*(.56+v*.37)+a(6*i+1);
          const f=fract(age);
          if(floor(f*6)!==j)continue;
          const n=i*37+floor(age)*29;
          const x=w*a(n+12);
          const depth=a(n+1272);
          const border=(abs(x/w-.5)*2)**2;
          const y=waterY+(h-waterY)*(.045+.285*border+depth*(.93-.285*border));
          const r=(1+f*(11+22*v))*(.32+1.12*depth)*u;
          if(f<.16){p.moveTo(x,y);p.lineTo(x+u*1.35,y-4.75*u*(1-f/.16))}
          p.moveTo(x+r,y);
          p.ellipse(x,y,r,r*(.12+.085*depth),0,0,TAU-.17);
          if(f>.3) {
            p.moveTo(x+r*.68,y+u*.7);
            p.ellipse(x,y+u*.7,r*.68,r*.085,0,0,PI+1);
          }
        }
        p.globalAlpha=.69*(1-j*.159);
        stroke(p,'#e9fcff',max(.6,u));
        p.globalAlpha*=.62;p.translate(0,u);
        stroke(p,'#275164',max(.48,u*.8));p.translate(0,-u);
      }
      p.restore();
    }


    const petalMark='M0 0C-1 -4 -4 -4 -2 -10Q-1 -13 0 -11 Q3 -13 4 -10 Q6 -6 0 0Z';
    function flower(x,y,s,rot,alpha,j){
      p.save();p.translate(x,y);p.rotate(rot);p.scale(s*(.72+.31*cos(rot*1.5)),s);
      p.globalAlpha=alpha;
      paint(p,petalMark,['#fff5e8','#ffad9e','#f97268','#ffd6c9'][j&3],'#bb435a84',.62);
      paint(p,'M0 -1Q2 -5 1 -9',null,'#fff0cecc',.68);
      p.restore();
    }
    function peach(t){
      for(let j=0;j<15;j++){
        const f=fract(t*(.083+a(j)*.065)+a(j+53));
        const x=w*(1.01-f*(.22+.51*a(48+j)))+u*28*sin(f*12+j);
        const y=h*((tall?.402:.213)+f*(tall?.31:.54))+14*u*sin(f*19+j);
        flower(x,y,(.35+a(112+j)*.6)*u,2*cos(8*f+2*j)+6*f,.85*sin(PI*f),j);
      }
    }
    // A carp is a tapered, flexing contour about a travelling sine wave.
    // Both the fins and the patches on its back use the same spine.
    const scales=[
      ['#842820','#dd5731','#f99a56','#ffcea1'],
      ['#a68465','#ffefc4','#fff8e8','#e3301e'],
      ['#771d13','#cd3220','#ff622b','#ffe5ae'],
      ['#8b5326','#da8c42','#ffc159','#fff5cd'],
      ['#5a5049','#eedfc9','#fff4e2','#c73428']
    ];
    function carp(cx,cy,size,rot,mirror,kind,phase,opacity) {
      if(opacity<.01)return;
      const [edge,coat,shine,spot]=scales[kind];
      const spine=q=>24*q*q*sin(phase-4.6*q);
      const width=q=>13*max(0,1-(q-.28)**2*2.5)*(.27+.73*sin(PI*(.31+.68*q)));
      p.save();p.translate(cx,cy);p.scale(mirror*size,size*.57);p.rotate(rot);
      p.globalAlpha=opacity;
      glow(p,cool,-39,9,92,29,.62);
      // Slowly sculling translucent pectoral and pelvic fins.
      for(const side of [-1,1]){
        p.save();p.translate(-23,side*7+spine(.29));p.scale(1,side);
        p.rotate(-.18+.24*cos(phase*1.75));
        paint(p,'M2 3Q-3 15 -16 13Q-14 6 -9 1Z',shine,edge,.6);
        paint(p,'M-4 5L-12 10M-2 3L-11 7',null,'#fbe5b5',.65);p.restore();
      }
      p.save();p.translate(-72,spine(.87));p.rotate(-.44*cos(phase-4.38));
      paint(p,'M4 -3 C-6 -3 -17 -16 -24 -14 Q-20 -4 -15 -1 Q-22 5 -25 14 Q-12 12 -7 5 3 3 Z',
        wash(p,0,0,-23,0,coat,shine,'#ffebc18a'),edge,.67);
      paint(p,'M-2 0L-18 -10 M-2 1L-16 7 M-4 0L-13 1',null,'#fff7d0ca',1.1);
      p.restore();
      p.beginPath();p.moveTo(0,0);
      p.quadraticCurveTo(-1,-7,-12,-10);
      for(let j=3;j<=19;j++)p.lineTo(-4*j,spine(j/22)-width(j/22));
      for(let j=19;j>=3;j--)p.lineTo(-4*j,spine(j/22)+width(j/22));
      p.quadraticCurveTo(-1,7,0,0);
      p.fillStyle=wash(p,0,-13,-2,13,edge,coat,shine,coat,edge);p.fill();stroke(p,edge,.58);
      p.save();p.clip();
      for(let j=0;j<4;j++){
        const q=.067+.189*j+kind*.008;
        dot(p,-q*88,spine(q)+sin(kind+2.6*j)*6,5.8+j%2*2,5.2,spot,cos(j)*1.64);
      }
      p.globalAlpha*=.46;
      for(let j=0;j<9;j++){
        const x=16+j*5.5;
        line(p,'#fffde7',.92,-x,spine(x/88)-2,-x+2,spine((x-1)/88)+2);
      }
      p.restore();
      for(let j=-1;j<2;j+=2){
        dot(p,-8,j*5.8,1.52,1.24,'#1f231e');
        dot(p,-7.6,j*5.77,.51,.52,'#fff5d6');
      }
      p.restore();
    }
    function splash(x,y,age,intensity){
      p.save();
      for(let i=0;i<4;i++){
        const f=(age-i*.135)/1.74;
        if(f<=0||f>1)continue;
        const r=(5+102*sqrt(f))*u*intensity;
        p.globalAlpha=.78*(1-f)**1.83;
        ring(x,y+u*1.7,r,r*.243,'#295260b5',1.82*u,i*.4+f*.62);
        ring(x,y,r,r*.243,'#fcfce9',1.59*u,i*.4+f*.62);
      }
      if(age>=0&&age<.6){
        glow(p,spark,x,y,73*u,21*u,(1-age/.6)*.89);
        for(let j=0;j<14;j++){
          const f=age/(.28+.32*a(j+76));
          if(f>1)continue;
          const dx=(a(j*7+152)-.5)*116*f*u;
          const dy=-(18+20*a(j*13))*u*4*f*(1-f);
          p.globalAlpha=1-f;
          dot(p,x+dx,y+dy,1.6*u,3*u,'#fff8dc',dx*.01);
        }
      }
      p.restore();
    }
    function stir(e,t){
      const age=t-e.time;
      if(age<0||age>4.58)return;
      const x=w*e.x,sy=h*e.y;
      const bank=max(boatY+h*.039,h*(.674+.025*(abs(e.x-.5)*2)**2));
      const y=clamp(sy,bank,h*.847);
      const interval=clamp((y-sy)/h,0,1)*.72;
      const ageWater=age-interval;
      const f=clamp(ageWater/3.86);
      const direction=e.x>.63?-1:e.x<.37?1:e.id%2?1:-1;
      if(age<interval+.32){
        const q=clamp(age/(interval+.001));
        const m=clamp(1-age/(interval+.32));
        glow(p,spark,x,sy,57*u,46*u,m*.86);
        for(let j=0;j<6;j++){
          const v=q*q*(1-.18*a(j));
          const dx=27*u*(sin(j*23.2+7*q)-sin(j*23.2));
          flower(x+dx,sy+(y-sy)*v,(.6+a(j+69)*.59)*u,age*(7+j)+j,m,j+e.id);
        }
      }
      if(ageWater<0)return;
      const v=direction*(1-(1-f)**2.64);
      const mag=e.velocity*.26+.829;
      for(let i=0;i<(e.velocity>.63?2:1);i++){
        const speed=i?153:247;
        const a0=i*1.2+.41*e.id;
        const posX=x+u*(v*speed-direction*(i?55:65));
        const posY=y+u*((i?17:0)+13*sin(5.7*f+a0)+21*f);
        const rot=.25*cos(6*f+a0)-.13+.24*cos(f*5.74);
        const op=smooth(f*13)*smooth(1.26-1.47*f);
        carp(posX,posY,mag*(i?.61:.88)*u,rot,direction,(e.index+i+5)%5,ageWater*8.4-i*1.43,.78*op);
        // Transport a few broken silver streaks over, not under, the fish.
        for(let j=0;j<8;j++){
          const x0=posX-u*direction*(13+62*a(j+312)),y0=posY+u*(a(53+j)*18-9);
          dot(p,x0+u*8*sin(t*2.2+j),y0,15*u*(.62+a(j+109)),u*.74,'#b7d4db59');
        }
      }
      splash(x,y,ageWater,mag);
      for(let j=0;j<4;j++){
        const offset=u*sqrt(f)*(36+j*24);
        flower(x+offset*cos(j*17+2),y+offset*.34*sin(j*17+2),u*.64,f*2.5+j,smooth(f*9)*smooth(1.1-1.49*f),j);
      }
      if(ageWater>.51)splash(x+direction*47*u,y+7*u,ageWater-.51,.39);
    }
    function press({x,y,index,velocity,time}){
      if(touches.length>=7)touches.shift();
      touches.push({x,y,index,velocity,time,id:counter++});
    }
    function draw({time,dt,still,energy,pointer}){
      t=still?0:time;
      power=still?0:energy;
      const target=(pointer.active?pointer.x*2-1:0);
      wind=still?0:wind+(target-wind)*(1-exp(-dt*3.2));
      p.lineCap=p.lineJoin='round';
      p.drawImage(river,bgX,bgY,river.naturalWidth*k,river.naturalHeight*k);
      crossing(t);
      p.fillStyle=cold;p.fillRect(0,0,w,h);
      atmosphere(t);swallows(t);sheen(t);
      for(let i=touches.length-1;i>=0;i--){
        const e=touches[i];
        if(still||time-e.time>4.58)touches.splice(i,1);
        else stir(e,t);
      }
      skiff(t,power);
      peach(t);drizzle(t);
    }
    return {resize,draw,press,destroy(){touches.length=0;off.width=off.height=0;paths.clear()}};
  };
  window.GuoyueScenes[key].assets=ratio=>[riverName(ratio),skiffName];
})();
