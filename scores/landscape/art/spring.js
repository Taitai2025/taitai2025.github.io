/* 弦上春山. An ink landscape in three native compositions, laid out
   around the moon rather than centered on the viewport. */
(() => {
  'use strict';
  const {PI,cos,sin,max,min,abs}=Math, tau=PI*2;
  function layout(r) {
    if(r<.89)return ['river-tall',720,1160,498,314,714,53];
    if(r<1.56)return ['river-mid',1290,1000,908,223,596,64];
    return ['river',2000,1000,1378,223,596,64];
  }
  function spring({ctx:p,asset}){
    let w,h,img,s,dx,dy,iw,ih,mx,my,shore,radius,clock=0;
    const shots=[];
    function ellipse(x,y,a,b,c) {
      p.beginPath();p.ellipse(x,y,a,b,0,0,tau);p.fillStyle=c;p.fill();
    }
    function glow(x,y,r,c,sy=1){
      p.save(); p.translate(x,y); p.scale(1,sy);
      const g=p.createRadialGradient(0,0,0,0,0,r);
      g.addColorStop(0,c);g.addColorStop(1,'rgba(255,227,161,0)');
      p.fillStyle=g;p.fillRect(-r,-r,r*2,r*2);p.restore();
    }
    function path(d,c,k=0) {
      p.beginPath();p.moveTo(d[0],d[1]);
      for(let i=2;i<d.length;i+=2)p.lineTo(d[i],d[i+1]);
      if(k){p.strokeStyle=c;p.lineWidth=k;p.stroke()}
      else {p.fillStyle=c;p.fill()}
    }
    function flight(x,y,z,phase,a,white=false) {
      const ink=white?'#fff3d8':'#142d31',shade=white?'#d7cba6':'#314443';
      const wing=sin(phase)*9-1;
      p.save();p.translate(x,y);p.scale(z,abs(z));p.rotate(a);
      p.beginPath();p.moveTo(-1,0);
      p.quadraticCurveTo(-1,wing*.82-2,-9,wing-1);
      p.quadraticCurveTo(-5,wing*.87+1,-2,1.9);
      p.lineTo(2,1.6);p.fillStyle=shade;p.fill();
      p.beginPath();p.moveTo(-5,1.7);p.quadraticCurveTo(-2,1,0,-.1);p.lineTo(4,.22);
      p.quadraticCurveTo(5,-2,7,-.8);p.lineTo(9.5,-.3);p.lineTo(6,.4);
      p.quadraticCurveTo(2,2.4,-5,1.7);p.fillStyle=ink;p.fill();
      p.beginPath();p.moveTo(.85,.64);p.quadraticCurveTo(3.5,wing*.72-2,11,wing-2);
      p.quadraticCurveTo(5,wing*.86+.93,1,1.68);p.lineTo(-2,1.9);
      p.fill();
      if(white)path([-2,1,-7,2,-9,2],'#152d30',.48);
      p.restore();
    }
    function ferry(x,y,z,t,light) {
      const C='#091e22', amber='#e0b56e', leaf='#725638';
      const phase=t*1.25, lean=sin(phase)*2.2;
      p.save();p.translate(x,y);p.scale(z,z);
      p.fillStyle='#081e21';
      for(let j=0;j<44;j++){
        const k=j/44, a=sin(t*2.71+j*9),b=cos(t*2.61+j*2);
        p.globalAlpha=(1-k)*.53; p.fillRect(a*27-16,1+k*13,24+b*14,.84);
      }
      for(let i=0;i<34;i++){
        const a=sin(i*4.4+t*2.4);
        p.globalAlpha=(.58+.35*a)*(1-i/34)*light;
        p.fillStyle='#f4c77d';p.fillRect(32+a*(i*.28+2),2+i*.93,3+sin(i*5+t*4)*1.7,.82);
      }
      p.globalAlpha=1;p.rotate(sin(t*2.34)*.012);
      // Raised prow, woven awning and a curved line along the gunwale.
      path([-48,-9,-37,-6,34,-6,42,-9,49,-14,45,-7,32,1,-32,1,-43,-4],C);
      path([-47,-8,-33,-5,34,-5,43,-9,48,-13],amber,.75);
      path([-6,-6,-5,-13,-1,-19,3,-20,22,-20,27,-16,30,-6],C);
      for(let j=0;j<5;j++){
        const n=j*5;
        path([n-4,-7,n-3,-14,n,-18,n+3,-19],leaf,.82);
        path([n,-16,n+2,-18],amber,.45);
      }
      path([25,-6,24,-14,26,-15,30,-6],leaf);
      path([-4,-7,3,-7,2,-17], '#041617');
      path([4,-8,20,-8,20,-11,5,-11],'#ca8742');
      for(let j=4;j<22;j+=3)path([j,-8,j,-12],C,.8);
      // The ferryman leans into the stroke. His hands and pole move together.
      const X=-18+lean, hand=X-6-3*cos(phase),Y=-16-sin(phase)*2;
      path([-23,-5,X-3,-15,X-1,-22,X+2,-22,-12,-7,-11,-6],C);
      ellipse(X,-23.2,2.35,3.4,C);
      path([X-6,-23.6,X+.9,-28.1,X+6,-24.2],C);
      path([X-5,-24.2,X+.7,-28.25],amber,.55);
      path([X,-20,hand+4,Y+2,hand,Y],C,2.05);
      path([X+2,-19,hand+5,Y+4,hand+4,Y+3],C,1.85);
      const m=1+cos(phase)*.42;
      path([hand-m*13,Y-13,hand+m*20,Y+20],C,1.25);
      p.globalAlpha=.23+.14*sin(phase);
      p.beginPath();p.ellipse(hand+m*19,Y+20,6+2.8*sin(phase),.75,0,0,tau);
      p.lineWidth=.7;p.strokeStyle='#fbda96';p.stroke();p.globalAlpha=1;
      path([31,-5,33,-27,37,-27],C,1.3);
      glow(37,-22,20,'rgba(255,166,68,'+(.54*light)+')');
      ellipse(37,-22.2,3,3.64,'#e77834');ellipse(37,-22.1,2.14,3.45,'#ffde77');
      ellipse(37,-22,1.15,2.55,'#fffbd5');
      path([37,-19,37+sin(t*3),-15],'#e55f27',.88);
      p.restore();
    }
    const world={
      resize(width,height){
        w=width;h=height;
        let file;
        [file,iw,ih,mx,my,shore,radius]=layout(w/h);
        img=asset(file+'.webp');
        s=max(w/iw,h/ih);
        // Keep the light and the ferry visible even on ultrawide screens.
        if(w/h>2.42)s=min(s,h/ih*1.21);
        dx=(w-iw*s)*.595;dy=(h-ih*s)*.374;
      },
      press({index,x,y,time,velocity}){
        const start=min(.78,max(.24,x)),Y=min(.69,max(.52,y));
        shots.push({start,Y,x,y,index,t:time,velocity});
        if(shots.length>9)shots.shift();
      },
      draw({time:t,still,energy,notes,pointer}){
        if(still){shots.length=0;t=clock} else clock=t;
        p.lineJoin='round';p.lineCap='round';
        if(dx>0){
          const b=dx+iw*s;
          p.drawImage(img,0,0,1,img.height,0,dy,dx+2,ih*s);
          p.drawImage(img,img.width-1,0,1,img.height,b-2,dy,w-b+2,ih*s);
        }
        p.drawImage(img,dx,dy,iw*s,ih*s);
        p.save();p.translate(dx,dy);p.scale(s,s);
        const sheen=.045+min(.2,energy*.19)+max(...notes)*.11;
        glow(mx,my,radius*3.2,'rgba(255,240,174,'+sheen+')');
        for(let i=0;i<6;i++) {
          const x=(i*.22+.19+.069*sin(.089*t+4*i))%1*iw;
          const y=shore*(.78+.21*sin(7*i+.017*t));
          glow(x,y,164+34*sin(i),'rgba(241,230,178,.052)',.09+.056*cos(i));
        }
        for(let i=0;i<112;i++){
          const a=sin(t*1.71+i*28.58),b=cos(t*1.08+i*71.65),k=i/112;
          p.globalAlpha=max(0,(.33*a+.16+.42*energy)*(1-k));
          p.fillStyle='#ffdf96';
          p.fillRect(mx+sin(i*7)*(47+k*97)+b*11,shore+k*155+a*1.78,4+20*b*b,.64+.54*k);
        }
        p.globalAlpha=1;
        const z=iw>1400?1.53:iw>900?1.35:1.15;
        const pos=iw*(.55+.106*sin(.088*t+.19)) + (pointer.active?3*(pointer.x-.5):0);
        ferry(pos,shore+42+3*sin(.45*t),z,t,1+.8*energy+.1*sin(4*t));
        // Flock wheels beyond the mountain pass. The near birds turn faster.
        for(let i=0;i<10;i++){
          const phase=i*2.47, wave=.108*t-i*.066-.45;
          const bx=mx-radius*1.56+sin(wave)*min(iw*.245,427)+sin(i*8)*21;
          const by=my-24+.65*radius*sin(.154*t+phase)+cos(i)*12+7*sin(.73*t+.4*i);
          const v=.65+.21*cos(phase);
          flight(bx,by,cos(wave)>0?v:-v,4.8*t+phase,sin(.37*t+i)*.2);
        }
        p.restore();
        for(let j=shots.length-1;j>=0;j--){
          const f=shots[j],u=t-f.t;
          if(u>4.65){shots.splice(j,1);continue}
          if(u<0)continue;
          const x=f.x*w,y=f.y*h,d=f.x<.48?1:-1;
          if(u<1.68){
            const r=8+(1-(1-u/1.68)**2)*min(w*.21,166);
            p.globalAlpha=(1-u/1.68)**2;
            glow(x,y,r,'rgba(255,230,173,.32)',.42);
            p.strokeStyle='#ffde94';
            for(let i=0;i<3;i++){
              p.beginPath();p.ellipse(x,y,r*(1-i*.16),r*(1-i*.16)*.17,0,0,tau);
              p.lineWidth=1.45-i*.35;p.stroke();
            }
          }
          const n=1+(f.index%3);
          for(let i=0;i<n;i++){
            const a=u-.16*i;if(a<0)continue;
            const q=a/4.25;
            const X=x+d*(q*w*.45+sin(q*4.5+i)*17);
            const Y=y-min(y-h*.12,h*.54)*(1-(1-q)**2)+cos(i*1.35+a*1.3)*10;
            p.globalAlpha=min(1,a*7)*max(0,1-q**2);
            flight(X,Y,(1.4-.69*q)*d*min(1.3,w/657+.37),a*8.2+2*i,-.17);
            flight(X,Y-1.4,(1.4-.69*q)*d*min(1.3,w/657+.37),a*8.2+2*i,-.17,true);
          }
          p.globalAlpha=1;
        }
      }
    };
    return world;
  }
  spring.assets=r=>[layout(r)[0]+'.webp'];
  (window.GuoyueScenes||={}).spring=spring;
})();
