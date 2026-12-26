// 琵琶 · 子弦 A3 · 五相、一、三、六、八品. The illustrated touch ribbon fans out on smaller displays.
// Its fine threads terminate at the actual left-hand positions, not the bridge.
(() => {
  'use strict'
  const key='lantern'
  const body=key+'-lute.webp'
  const {min,max,abs,pow,sin,cos,PI}=Math, tau=2*PI
  const clamp=(a,l=0,h=1)=>min(h,max(l,a))
  const smooth=x=>x*x*(3-2*x)
  const nx=171, bx=884, course=0
  const stops=[5,7,9,12,14].map(n=>nx+(bx-nx)*(1-pow(2,-n/12)))
  const contact=stops.map(x=>x===nx?x:x-(bx-x)*.0115)
  const wire=(i,x)=>(i-1.5)*(11.25+(15-11.25)*(x-nx)/(bx-nx))
  const sy=x=>wire(course,x)
  const registry=window.GuoyueInstruments ||= {}
  registry[key]=function({ctx:c,asset}){
    const lute=asset(body)
    let w=0,h=0,cs=1,sn=0,s=1,depth=1,ux=0,uy=0
    let dot=4,points,outreach,distance,margin,start,end,last=-1,phase=0
    function resize(width,height){
      w=width;h=height
      const ratio=w/h
      s=min(w/1020,h/263)
      depth=clamp(h/(s*366),0.72,1)
      const angle=clamp((3.2-ratio)*.105,.054,.154)
      cs=cos(angle);sn=sin(angle)
      ux=(w/s-1000*cs)*.5;uy=h*.478/s+773*sn
      // y<0 is the treble edge. Use a low arc of five gold beads for entry.
      dot=clamp(4.6/s,5.1,13.6)
      margin=clamp(28/s,54,103)
      const pad=clamp(51/s,67,162),mx=max(417,(24/s-ux+sn*183)/cs+2*pad)
      distance=min(max(131*depth,clamp(65/s,73,178)),(uy-sn*(mx+2*pad)-20.9/s)/cs-.082*pad)
      points=contact.map((base,i)=>{
        const x=mx+(i-2)*pad
        const y=-distance-(4-(i-2)**2)*.027*pad
        return {x,y,base,tip:sy(base)*depth}
      })
      start=-distance+min(.37*distance,.82*margin)
      end=min(...points.map(p=>p.tip))-1.4
      outreach=max(46/s,79)
    }
    function hit(x,y){
      if(!w||!h||!(x>=0&&x<=1&&y>=0&&y<=1))return -1
      const X=x*w/s-ux,Y=y*h/s-uy
      const u=cs*X-sn*Y,v=sn*X+cs*Y
      if(v>margin||v<points[2].y-margin)return -1
      // Keep a full finger-width plateau on either side of each virtual bead.
      const t=smooth(clamp((v-start)/(end-start)))
      const col=i=>points[i].x*(1-t)+contact[i]*t
      if(u<col(0)-outreach||u>col(4)+outreach)return -1
      for(let i=1;i<5;i++)if(u<(col(i)+col(i-1))*.5)return i-1
      return 4
    }
    function ring(x,y,r,color,l=0){
      c.beginPath();c.arc(x,y,r,0,tau)
      if(l){c.strokeStyle=color;c.lineWidth=l;c.stroke()}
      else{c.fillStyle=color;c.fill()}
    }
    function bloom(x,y,r,col,op){
      const g=c.createRadialGradient(x,y,0,x,y,r)
      g.addColorStop(0,col+'ff');g.addColorStop(.29,col+'8c');g.addColorStop(1,col+'00')
      c.globalAlpha=op;ring(x,y,r,g);c.globalAlpha=1
    }
    function stroke(color,width,alpha=1){
      c.strokeStyle=color;c.lineWidth=width;c.globalAlpha=alpha;c.stroke();c.globalAlpha=1
    }
    function segment(x,y,u,v){
      c.beginPath();c.moveTo(x,y);c.lineTo(u,v)
    }
    function string(j,power,pressed,t,guide){
      const playing=j===course&&pressed>=0
      const x0=playing?stops[pressed]:nx
      const y=x=>wire(j,x)*depth
      const q=max(.71/s,.94),thick=max(.94/s,1+j*.39)
      // The stationary segment from nut to stopped fret does not vibrate.
      c.beginPath();c.moveTo(nx,y(nx))
      if(playing){
        c.lineTo(x0,y(x0))
        const amp=power*clamp(1.5/s,2.35,4.34)
        const n=24
        for(let k=1;k<=n;k++){
          const z=k/n,x=x0+(bx-x0)*z
          c.lineTo(x,y(x)+amp*(sin(t*59)*sin(PI*z)+.4*sin(t*86)*sin(tau*z)))
        }
      }else c.lineTo(bx,y(bx))

      c.save();c.translate(1.1,3.7);stroke('#1b0704',thick+q*.65,.29);c.restore()
      stroke('#2c140d',thick+q*1.23,.92)
      stroke(j===course?'#ffdf90':j<2?'#e8dcc5':'#c69365',thick)
      c.save();c.translate(0,-thick*.21);stroke('#fff6dc',thick*.44,j===course?.94:.63);c.restore()
      if(playing){
        stroke('#ffb341',q*6,.24*power)
        stroke('#ffdf6a',q*2,power)
        stroke('#fff9d3',q,power)
      }
      if(j===course&&guide>=0){
        const a=stops[guide]
        segment(a,y(a),a+(bx-a)*.071,y(a+(bx-a)*.071))
        stroke('#43f8d2',q*7,.43);stroke('#a5ffe1',q*1.9)
      }
    }
    function marker(i,e,guide,t){
      const {x,y,base,tip}=points[i],d=dot
      const guided=guide===i, active=e>.033, shade=guided?'#3aeccd':'#ffba43'
      const pulse=.5+.5*cos(4.5*t)
      const fret=stops[i]
      const q=max(.72/s,1)
      // A cubic with linearly spaced y controls has x(t)=smoothstep(t).
      // This is the same curve as the moving column centres inside hit().
      c.beginPath();c.moveTo(x,y);c.lineTo(x,start)
      c.bezierCurveTo(x,start+(end-start)/3,base,end-(end-start)/3,base,end)
      c.lineTo(base,tip)
      stroke('#160e09',q*2,.38)
      stroke(guided?'#8bffeb':active?'#fff2b3':'#ffdb88',q*(guided?1.65:active?1.43:1),guided?1:.63+e*.37)
      if(guided||active){
        stroke(shade,q*5,guided?.27:e*.26)
        segment(fret,-24*depth,fret,24*depth)
        stroke(shade,q*7,(guided?1:e)*.3);stroke(guided?'#94fff0':'#ffed97',q*1.45,guided?1:e)
      }
      bloom(base,tip,d*(guided||active?3.4:1.83),shade,guided?.87:.53+e*.47)
      ring(base,tip,d*.67,'#38190f')
      ring(base,tip,d*(guided?1:.49),guided?'#aefde6':'#fff5bd')
      bloom(x,y,d*4,shade,.57+.37*e)
      ring(x,y,d*1.46,'#532a15',d*.44)
      ring(x,y,d*1.45,'#ffde95',d*.21)
      ring(x,y,d*1.13,'#4d210f')
      ring(x,y,d*.84,'#ffed9d');ring(x-d*.17,y-d*.2,d*.58,'#fffbdb')
      if(active){
        bloom(x,y,d*5,'#ffc147',.72*e);ring(x,y,d,'#fffbdc')
        ring(x,y,d*(2.19+.47*pulse),'#ffec96',d*.29)
      }
      if(guided){
        const radius=d*(3.06+.31*pulse)
        bloom(x,y,d*5.2,'#18ffcb',.73)
        ring(x,y,radius,'#063e37',d*.65);ring(x,y,radius,'#85ffe2',d*.39)
        ring(x,y,radius*.77,'#c8fff5',d*.15)
        ring(x,y,d*1.17,active?'#fff3ad':'#ddfff3')
      }
    }
    function gesture(e,held,still,t){
      if(e<.04)return
      const x=825,y=sy(x)*depth
      bloom(x,y,26,'#ffb133',e*.71)
      // Five short nail strokes. Thumb returns from the opposite side.
      const n=held?5:1
      for(let j=0;j<n;j++){
        const a=still?.46:held?(phase*2.3+1-j/5)%1:clamp(.35+phase*4)
        if(a>.63)continue
        const sx=x+6.6*(j-2),d=j===4?-1:1
        const py=y+d*(16-42*a),opacity=e*(1-a/.63)
        c.beginPath();c.moveTo(sx-3,py+15*d);c.quadraticCurveTo(sx+5,py+6*d,sx-2,py-8*d)
        stroke('#8d360f',4.4,.44*opacity);stroke('#ffefb2',2.21,opacity)
        bloom(sx,py,12,'#ffce57',opacity)
        ring(sx,py,2.6,'#fff7cc')
      }
    }
    function draw({time,dt,still,notes,active,guide,held}){
      if(!w||!h)return
      if(!still){
        phase=active!==last?0:phase+clamp(dt,0,.05)
        last=active
      }
      const t=still?0:time
      const a=active>=0&&(held||notes[active]>.026)?active:-1
      const energy=a<0?0:max(held?.81:0,notes[a])
      c.save();c.translate(ux*s,uy*s);c.scale(s,s);c.rotate(-Math.atan2(sn,cs))
      c.lineCap='round';c.lineJoin='round'
      c.imageSmoothingEnabled=true;c.imageSmoothingQuality='high'
      c.drawImage(lute,-20,-230*depth,1040,460*depth)
      for(let j=0;j<4;j++)string(j,energy,a,t,guide)
      gesture(energy,held,still,t)
      for(let i=0;i<5;i++)marker(i,a===i?energy:notes[i]*.71,guide,t)
      c.restore()
    }
    return {resize,hit,draw}
  }
  registry[key].assets=()=>[body]
})()
