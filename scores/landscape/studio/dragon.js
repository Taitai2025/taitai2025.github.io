// Cloud dragons on a barrel drum, a southern woodblock and a hand gong.
// The three painted layers are independent. All motion is driven by the player's clock.
(() => {
  'use strict'
  const name = 'dragon'
  const files = ['dragon-drum.webp', 'dragon-wood.webp', 'dragon-gong.webp']
  const TAU = Math.PI * 2
  const {sin, cos, hypot, min, max, abs, exp} = Math
  const clamp = (v,a=0,b=1) => min(b,max(a,v))
  const lerp = (a,b,t) => a+(b-a)*t
  const registry = window.GuoyueInstruments ||= {}
  registry[name] = function({ctx:c,asset}) {
    const [drum,wood,gong] = files.map(k=>asset(k))
    const last = new Float32Array(5), start = new Float64Array(5).fill(-10)
    const strikes = [{at:-10},{at:-10}]
    let w=0,h=0,cx,cy,rx,ry,wx,wy,ws,theta,sn,cs,gx,gy,gr,scale,small
    let marks,spots,prev=-1,pressed=false,next=0
    function resize(width,height) {
      w=width; h=height; cx=w*.5
      small=clamp((3.15-w/h)/1.27)
      rx=min(h*.846,w*(.217+.045*small))
      ry=min(h*.307,rx*.602)
      cy=h*.5-ry*.52
      const wing=cx-rx
      wx=wing*.504
      wy=h*(.529+.078*small)
      theta=lerp(-.24,-.51,small);sn=sin(theta);cs=cos(theta)
      ws=min(wing*(.00392+.00009*small),h*.00371)
      gx=w-wing*.485
      gy=h*(.55+.066*small)
      gr=min(wing*.421,h*.351)
      scale=clamp(min(w/705,h/248),.72,1.32)
      marks=[
        [cx,cy],[cx-.529*rx,cy-.063*ry],[cx+(.86+.036*small)*rx,cy-.088*ry],
        [wx+26*ws*sn,wy-26*ws*cs],[gx,gy]
      ]
      spots=marks.slice()
      start.fill(-10)
      for (let i=0;i<2;i++) strikes[i].at=-10
      last.fill(0);prev=-1;pressed=false
    }

    // Make the whole rim playable, including the front of the shell and the brass tacks.
    function hit(x,y){
      if(!w || !h || !(x>=0&&y>=0&&x<=1&&y<=1))return -1
      x*=w;y*=h
      const a=(x-cx)/rx,b=(y-cy)/ry,q=a*a+b*b
      if(q<=.34*.34)return 0
      if(q<=.721*.721)return 1
      if(q<=1.01)return 2
      const dx=x-wx,dy=y-wy,d=max(10,ws*16)
      if(abs(cs*dx+sn*dy)<=108*ws+d && abs(cs*dy-sn*dx)<=52*ws+d)return 3
      if(hypot(x-gx,y-gy)<=gr+max(10,gr*.095))return 4
      if(q<=1.27 || (b>=0&&abs(a)<1.04&&b<=1.07+Math.sqrt(max(0,1-a*a))))return 2
      return -1
    }
    function oval(x,y,ux,uy,fill,line,width){
      c.beginPath();c.ellipse(x,y,ux,uy,0,0,TAU)
      if(fill){c.fillStyle=fill;c.fill()}
      if(line){c.lineWidth=width;c.strokeStyle=line;c.stroke()}
    }
    function glow(x,y,r,color,k) {
      if(k<=0)return
      const g=c.createRadialGradient(x,y,0,x,y,r)
      g.addColorStop(0,color+'ff');g.addColorStop(.36,color+'8e');g.addColorStop(1,color+'00')
      c.save();c.globalAlpha*=clamp(k);oval(x,y,r,r,g);c.restore()
    }
    function marker(i,guide,t,k){
      const [x,y]=marks[i],d=3.63*scale,lit=i===guide
      const pulse=.5+.5*sin(t*4.3),r=d*(3.82+.5*pulse)
      if(lit){
        glow(x,y,2.12*r,'#00d8b7',.85)
        oval(x,y,r,r,'#073e355d','#0c5047',3.6*scale)
        oval(x,y,r,r,null,'#87ffe1',2*scale)
        oval(x,y,r*.76,r*.76,null,'#dbfff5',.91*scale)
      }else glow(x,y,5.6*d,'#ffb229',.63)
      if(k>.02){
        const z=d*(2.6+.45*pulse)
        glow(x,y,8*d,'#ffaa19',.77*k)
        c.save();c.globalAlpha=k
        oval(x,y,z,z,'#ffbe4b88','#81411c',2.24*scale)
        oval(x,y,z,z,null,'#fff7c3',1.32*scale)
        c.restore()
      }
      const radius=d*(1.04+.33*k+(lit?.28:0))
      oval(x,y,radius+scale,radius+scale,'#ffdf90','#734122',.68*scale)
      oval(x,y,radius,radius,lit?'#edfffe':'#fffadc',lit?'#095248':'#713411',1.16*scale)
    }
    function mallet(ax,ay,bx,by,width,kind,lower) {
      // Local +x runs from the hand towards the striking tip. The reflection
      // stays above the shaft for both left- and right-handed downstrokes.
      const L=hypot(bx-ax,by-ay)
      if(L<width*3)return
      c.save();c.translate(ax,ay)
      const angle=Math.atan2(by-ay,bx-ax)
      c.rotate(angle)
      if(bx<ax)c.scale(1,-1)
      function band(...stops) {
        const g=c.createLinearGradient(0,-width,0,width)
        stops.forEach((s,i)=>g.addColorStop(i/(stops.length-1),s))
        return g
      }
      function bar(x,end,r,r2,fill,stroke) {
        c.beginPath();c.moveTo(x,-r);c.lineTo(end,-r2)
        c.quadraticCurveTo(end+.64*r2,0,end,r2)
        c.lineTo(x,r);c.quadraticCurveTo(x-r,0,x,-r)
        c.fillStyle=fill;c.fill()
        if(stroke){c.strokeStyle=stroke;c.lineWidth=.66*scale;c.stroke()}
      }
      const flat=kind===2,red=kind===0
      const cane=band('#804421','#ffdea0','#edb96d','#b46628','#551d07')
      const gilt=band('#aa6225','#fffcd0','#e4b055','#884208')
      const radius=flat?1.55:kind===1?.84:.82
      c.save()
      const shift=width*(.4+1.29*lower),flip=bx<ax?-1:1
      c.translate(shift*(.77*cos(angle)+sin(angle)),flip*shift*(cos(angle)-.77*sin(angle)))
      c.globalAlpha*=.095
      for(let i=0;i<4;i++){
        const blur=i*.32*width
        bar(width*.34,L,width*1.16+blur,width*radius+blur,'#170d09')
      }
      c.restore()
      bar(0,L,width*.93,width*radius,cane,'#4e230f')
      c.fillStyle='#fff3cd61';c.fillRect(.28*L,-.47*width,.66*L,.15*width)
      const grip=band('#591008','#e14522','#a82112','#551007','#2e0705')
      if(red){
        bar(0,L*.334,width*1.11,width*1.01,grip,'#3c0e08')
        c.lineWidth=scale*.73;c.strokeStyle='#ff91547c'
        for(let x=2*width;x<L*.30;x+=1.03*width){
          c.beginPath();c.moveTo(x,-width);c.lineTo(x+.65*width,width);c.stroke()
        }
        for(const z of [0,.30,.34,.74,.78])bar(z*L,z*L+width*.49,width*(z<.4?1.1:.92),width*(z<.4?1.07:.9),gilt)
        bar(L*.756,L*.777,.92*width,.9*width,grip)
        oval(L,0,width*.66,width*.78,band('#f8c982','#fdeecc','#bc7336','#6a3619'),'#814518',.58*scale)
      }else if(!flat){
        const r=width*2.36,g=c.createRadialGradient(L-r*.42,-r*.51,0,L,0,r)
        ;['#ffe7bb','#ce7933','#823718','#382008'].forEach((s,i)=>g.addColorStop(i/3,s))
        oval(L,0,r,r,g,'#391206',.8*scale)
        bar(L-r*1.52,L-r*.95,width*1.13,width*1.05,gilt)
      }else{
        bar(L*.02,L*.29,width,width*1.17,grip)
        for(const z of [.28,.32])bar(z*L,z*L+width*.44,width*1.24,width*1.23,gilt)
      }
      c.restore()
    }

    function press(i,time,position) {
      start[i]=time
      if(i>=3)return
      let [x,y]=marks[i]
      if(position && hit(position.x,position.y)===i) {
        let a=(position.x*w-cx)/rx,b=(position.y*h-cy)/ry
        const p=max(1,hypot(a,b)/.925)
        x=cx+rx*a/p;y=cy+ry*b/p
      }
      spots[i]=[x,y]
      const arm=abs(x-cx)<rx*.24 ? next : x<cx?0:1
      strikes[arm]={at:time,x,y,index:i}
      next=1-arm
    }
    function ripple(x,y,r,k,ratio=1){
      if(k<=0||r<=0)return
      c.save();c.globalAlpha=clamp(k)
      oval(x,y,r,r*ratio,null,'#7c350777',2.37*scale)
      oval(x,y,r,r*ratio,null,'#ffface',1.5*scale)
      oval(x,y,r*.81,r*.81*ratio,null,'#fff9cdbe',.9*scale)
      c.restore()
    }
    function draw({time,still,notes,active,guide,held,position}){
      if(!w||!h)return
      const t=still?0:time
      if(start[active]>t || start[3]>t || start[4]>t){start.fill(-10);last.fill(0);strikes[0].at=strikes[1].at=-10}
      if(still){start.fill(-10);strikes[0].at=strikes[1].at=-10}
      for(let i=0;i<5;i++){
        const key=active===i
        const down=key && held && (!pressed || prev!==active)
        if(!still && (down || notes[i]>last[i]+.008 || (key&&active!==prev&&notes[i]>.01))) {
          press(i,t,key?position:null)
        }
        last[i]=notes[i]
      }
      prev=active;pressed=held
      const rest=(d,r)=>d<0||d>r?0:1-clamp((d-.032)/(r-.032))**1.26
      const age=t-start[3],second=age>.109?age-.109:age
      const blockBeat=rest(second,age>.109?.20:.108)
      const gongAge=t-start[4]
      const shake=gongAge>1.6?0:sin(gongAge*27)*exp(-gongAge*3.8)
      const swing=gongAge>1.6?0:sin(gongAge*13)*exp(-gongAge*3.3)
      const hitGong=rest(gongAge,.28)
      c.save()
      c.lineCap='round';c.lineJoin='round'
      c.drawImage(drum,cx-1.2*rx,cy-108*ry/95,2.4*rx,324*ry/95)
      c.save()
      c.translate(wx,wy+ws*blockBeat*3);c.rotate(theta+.012*blockBeat)
      c.scale(ws,ws)
      c.drawImage(wood,-132,-84,264,204)
      c.restore()
      c.save()
      c.translate(gx,gy-gr*1.23);c.rotate(.073*swing)
      c.scale(gr/100*(1-.041*shake),gr/100);c.translate(0,123)
      c.drawImage(gong,-122,-152,244,272)
      if(gongAge<.55)ripple(0,0,14+161*gongAge,.91*(1-gongAge/.55))
      c.restore()
      // The moving strike and the tutorial highlight are independent.
      c.save()
      oval(cx,cy,rx,ry);c.clip()
      for(let i=0;i<3;i++){
        const a=t-start[i], [x,y]=spots[i]
        if(a<.51){
          const k=1-a/.51
          glow(x,y,(.41-.055*i)*rx,'#fff3b9',k)
          ripple(x,y,rx*(.06+1.64*a),k,ry/rx)
        }
      }
      c.restore()
      const [xx,yy]=marks[3]
      if(second<.21)ripple(xx,yy+ws*blockBeat*3,ws*(12+186*second),1-second/.21,.79)
      // An arcing rebound after each impact, with alternating hands for repeated centre strokes.
      for(let i=0;i<2;i++){
        const sign=2*i-1,stroke=strikes[i],age=t-stroke.at
        const down=rest(age,.31)
        let x=cx+sign*rx*(i?.39:.305),y=cy+ry*(i?.442:.305)
        if(down){
          x=lerp(x,stroke.x,down)
          y=lerp(y,stroke.y,down)-sin(down*Math.PI)*ry*(stroke.index===0?.36:.26)
        }
        mallet(cx+sign*rx*(.99+.08*small),h*.946,x,y,5.45*scale,0,1-down)
      }
      mallet(max(6*scale,wx-ws*96),max(9*scale,wy-ws*123),
        xx+lerp(24*ws,0,blockBeat),yy-lerp(37*ws,3*ws,blockBeat),3.8*scale,1,1-blockBeat)
      mallet(min(w-7*scale,gx+gr*1.02),min(h-7*scale,gy+gr*1.045),
        gx+.46*gr*(1-hitGong),gy+.27*gr*(1-hitGong),4*scale,2,1-hitGong)
      for(let i=0;i<5;i++)marker(i,guide,t,max(notes[i],active===i&&held?.81:0))
      c.restore()
    }
    return {resize,hit,draw}
  }
  registry[name].assets=()=>files.slice()
})()
