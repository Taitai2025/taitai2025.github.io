(() => {
  'use strict'
  const key = 'harvest'
  const bank = window.GuoyueInstruments ||= {}
  const bamboo = 'harvest-bamboo.webp', silk = 'harvest-silk.webp'
  const holes = [176,319,496,701,842,1023]  // From the blowing end, 6 ... 1.
  const marks = [230.5,406.5,597.5,770.5,947] // Five separate silk bindings.
  // Tongyin = low sol. A one means a covered hole. 5 and 6 are overblown.
  const covered = [0b111000,0b110000,0b100000,0b011111,0b111110]
  const tau = 2*Math.PI
  const clamp = (n,a,b)=>Math.min(b,Math.max(a,n))
  bank[key] = function ({ctx:c, asset}) {
    const shaft=asset(bamboo), pendant=asset(silk)
    let width=0,height=0, angle=0, sn=0,cs=1, scale=1,depth=1, dot=1
    let boundaries, sway=0, velocity=0, fit=1, tilt=0
    function resize(w,h) {
      width=w; height=h; scale=Math.max(.001,w/1200)
      const H=h/scale
      angle=-clamp((H-193)*.00068,.047,.272)
      cs=Math.cos(angle); sn=Math.sin(angle)
      depth=clamp(1+(H-380)*.00078,.95,1.22)
      dot=clamp(5.05/scale,6.1,12.9)
      const wide=clamp((414-H)/148,0,1)
      fit=1-.32*wide
      tilt=.235*wide
      // Vertical dividers let small hands slide horizontally or along the shaft.
      // Keep every bead within its zone, including on a strongly tilted mobile view.
      const pitch=clamp(45/scale,170*cs,200*cs)
      boundaries=marks.slice(1).map((x,i)=>{
        const mid=(x+marks[i])*.5-600
        const edge=clamp((470-w)/100,0,1)
        return (1-edge)*mid*cs+edge*((i-1.5)*pitch-10)-sn*depth*38
      })
    }
    function hit(x,y) {
      if(!width || !height || !(x>=0&&x<=1&&y>=0&&y<=1))return -1
      const u=(x-.5)*1200,v=(y-.5)*height/scale
      const ny=(cs*v-sn*u)/depth
      if(Math.abs(ny)>91+Math.min(52,14/scale))return -1
      let i=0
      while(i<4&&u>=boundaries[i]) ++i
      return i
    }
    const ellipse=(x,y,rx,ry,col)=>{
      c.fillStyle=col;c.beginPath();c.ellipse(x,y,rx,ry,0,0,tau);c.fill()
    }
    function line(x,y,rx,ry,col,w){
      c.lineWidth=w;c.strokeStyle=col;c.beginPath();c.ellipse(x,y,rx,ry,0,0,tau);c.stroke()
    }
    function bloom(x,y,r,color,opacity) {
      const g=c.createRadialGradient(x,y,0,x,y,r)
      g.addColorStop(0,color+'ff');g.addColorStop(.38,color+'85');g.addColorStop(1,color+'00')
      c.globalAlpha=opacity;ellipse(x,y,r,r,g);c.globalAlpha=1
    }
    function bore(x,guide,closed,energy) {
      const y=-7, tint=guide?'#32ebce':'#ffbd49', light=guide?'#bdfff1':'#fff1b7'
      if(closed){
        const fill=c.createRadialGradient(x-7,y-12,0,x,y,29)
        fill.addColorStop(0,guide?'#f0ffef':'#fffce5')
        fill.addColorStop(.55,guide?'#8cf7db':'#ffe092')
        fill.addColorStop(.84,guide?'#32c3ab':'#ffb443')
        fill.addColorStop(1,guide?'#0d625e':'#9f4812')
        bloom(x,y,48,tint,.55*energy)
        c.globalAlpha=energy;ellipse(x,y,26.3,24.5,fill)
        line(x,y,27,25.3,light,1.5)
        line(x,y,23.3,21.6,guide?'#14776665':'#b05b166c',1.4)
        ellipse(x-7,y-12,7,2.4,'#ffffe8a3')
        c.globalAlpha=1
      }else{
        c.globalAlpha=energy*.84
        line(x,y,26.5,24.7,tint,2)
        c.globalAlpha=1
      }
    }
    function marker(i,x,guide,pressed,t) {
      const y=48, r=dot, selected=i===guide, k=pressed
      const wave=.5+.5*Math.sin(4.4*t)
      bloom(x,y,4.1*r,'#ffe28c',.53)
      c.save();c.translate(x,y);c.scale(1,1/depth)
      line(0,0,r*1.42,r*1.42,'#ffdf92d8',Math.max(1.04, .68/scale))
      ellipse(0,0,r*1.07,r*1.07,'#5e250c')
      ellipse(0,0,r*.83,r*.83,'#fff6cc')
      if(k>.025){
        bloom(0,0,r*5.2,'#ffbf39',.85*k)
        c.globalAlpha=k
        const extent=r*(2.2+.58*wave)
        line(0,0,extent,extent,'#ffecab',r*.31)
        ellipse(0,0,r*1.08,r*1.08,'#fffde4')
        c.globalAlpha=1
      }
      if(selected){
        const extent=r*(3.1+.32*wave)
        bloom(0,0,extent*1.66,'#1cfede',.89)
        line(0,0,extent,extent,'#074d41',r*.6)
        line(0,0,extent,extent,'#7fffe4',r*.38)
        line(0,0,extent*.77,extent*.77,'#ddfff1',r*.12)
        ellipse(0,0,r*1.24,r*1.24,k>.15?'#fff3ba':'#ddfff5')
      }
      c.restore()
    }
    function wind(index,energy,t){
      const mask=covered[index]
      const j=holes.findIndex((_,k)=>!(mask&(32>>k)))
      const x=holes[j]
      c.save()
      // A tapering thread of breath above the first vent, never through a stopped hole.
      const room=(height/(2*scale)+sn*(x-600)-16)/depth
      c.translate(x,-29)
      c.scale(x>810?-1:1,clamp((room-29)/133,.47,1))
      c.translate(-x,29)
      const g=c.createLinearGradient(x,-35,x+320,-120)
      g.addColorStop(0,'#fff9d900');g.addColorStop(.18,'#fff9dd99')
      g.addColorStop(.6,'#f5de91a8');g.addColorStop(1,'#ffcc8600')
      c.strokeStyle=g
      for(let k=0;k<4;k++){
        const h=29*Math.sin(t*2.7+k*.67), rise=46+5*k
        c.globalAlpha=energy*(.75-.13*k)
        c.lineWidth=1.7-.32*k
        c.beginPath();c.moveTo(x-2,-29);c.bezierCurveTo(x+11,-144-k*3,x+115,-70-rise-h,x+189,-90+h*.5)
        c.quadraticCurveTo(x+266,-55-h*.63,x+377,-133+h)
        c.stroke()
      }
      for(let k=0;k<9;k++){
        const u=(k*.438+t*.59)%1, xx=x+278*u*u+12*Math.sin(k+t*2.3)
        const yy=-27-98*Math.sin(u*2.88)-13*Math.cos(2*k+t)
        bloom(xx,yy,7,'#fdda8c',.48*energy*Math.sin(u*Math.PI))
        c.globalAlpha=energy*Math.sin(u*Math.PI)*.9
        ellipse(xx,yy,1.7,1.3,'#fff1bf')
      }
      c.restore()
    }
    function draw({time,dt,still,notes,active,guide,held}) {
      if(!width || !height)return
      const t=still?0:time
      const power=active<0?0:held?1:notes[active]
      const playing=power>.08
      const showing=playing?active:guide
      const strength=playing?(held?1:clamp(power*2.8,0,1)):1
      c.save()
      c.imageSmoothingQuality='medium'
      c.translate(width*.5,height*.5);c.rotate(angle);c.scale(scale,scale*depth);c.translate(-600,0)
      if(!still){
        const step=clamp(dt,0,.046)
        velocity+=((.103*power-sway)*38-6.6*velocity)*step
        sway+=velocity*step
      }
      c.save()
      c.translate(1102,74)
      c.rotate(tilt+(still?0:(sway+.019*Math.sin(t*1.49)+power*.03*Math.cos(t*4.4))*fit*fit))
      c.scale(fit,fit)
      c.drawImage(pendant,-326,-16,368,208)
      c.restore()
      c.drawImage(shaft,-112,-112,1424,265)
      if(showing>=0){
        const mask=covered[showing]
        for(let j=0;j<6;j++)bore(holes[j],!playing,mask&(32>>j),strength)
        if(playing&&!still)wind(active,power,t)
      }
      for(let i=0;i<5;i++)marker(i,marks[i],guide,active===i?power:notes[i]*.63,t)
      c.restore()
    }
    return {resize,hit,draw}
  }
  bank[key].assets=()=>[bamboo,silk]
})()
