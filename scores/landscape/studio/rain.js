(() => {
  'use strict'
  const bank = window.GuoyueInstruments ||= {}
  const body='rain-resonator.webp', rod='rain-neck.webp', bow='rain-bow.webp'
  const tau=2*Math.PI
  const clamp=(n,a,b)=>Math.min(b,Math.max(a,n))
  const course=i=>i<0?-1:i<3?0:1
  const finger=i=>i<0?0:i<3?i:i-3
  const gold='#ffc059', jade='#63ffe0'
  bank.rain=function({ctx:c,asset}){
    const resonator=asset(body),neck=asset(rod),arch=asset(bow)
    let w,h,H,scale,r,dx,dy,ny,px,at,low,high,end,radius,stops,points,split1,split2
    let phase=0,pressure=0,travel=0
    const X=x=>1168+(x-1168)*r
    const Y=y=>H*.55+(y-208)*r
    const stringY=(j,x)=>at[j]+(end[j]-at[j])*(x-px)/(X(982)-px)
    function resize(width,height){
      w=width;h=height
      scale=Math.max(.001,w/1200);H=h/scale
      r=clamp((H-23)/354,.69,1.29)
      dx=X(844)/844;dy=clamp(H/380,.695,1.58)
      ny=Y(120)-120*dy
      px=97*dx
      const mid=H*.572
      const gap=clamp(46/scale,H*.231,H*.337)
      at=[mid-.5*gap,mid+.5*gap]
      end=[Y(207.5),Y(222.5)]
      // Project the first two whole-tone stops. The qianjin is the near end
      // of the view. Open-note beads sit just inside the freely vibrating span.
      stops=[0,2,4].map(n=>{
        const f=1-Math.pow(2,-n/12)
        return px+(X(982)-px)*(4.08*f)/(1+3.08*f)
      })
      radius=clamp(5.1/scale,6.2,13)
      points=[0,1,2,3,4].map(i=>{
        const x=finger(i)?stops[finger(i)]:px+64*dx
        return {x,y:stringY(course(i),x)}
      })
      split1=(points[0].x+points[1].x)*.5
      split2=(points[1].x+points[2].x)*.5
      low=Math.max(0,px-47*dx)
      high=X(823)
    }
    function hit(x,y){
      if(!w||!h||!(x>=0&&x<=1&&y>=0&&y<=1))return -1
      const u=1200*x, v=y*H
      if(u<low||u>high)return -1
      const a=stringY(0,u),b=stringY(1,u),mid=(a+b)/2
      // Treat the two strings as neighboring lanes even where perspective narrows the gap.
      if(Math.abs(v-mid)>Math.max(.5*(b-a)+clamp(24/scale,43,109),48/scale))return -1
      // Give the last inner-string bead a little more room on the bridge side.
      const blend=clamp(1-Math.abs(u-points[2].x)/196,0,1)
      const extra=blend*clamp(17/scale-.5*(b-a),0,.16*(b-a))
      if(v<mid+extra)return u<split1?0:u<split2?1:2
      return u<split1?3:4
    }
    function spot(x,y,r,col){
      c.fillStyle=col;c.beginPath();c.arc(x,y,r,0,tau);c.fill()
    }
    function glow(x,y,s,col,a){
      const g=c.createRadialGradient(x,y,0,x,y,s)
      g.addColorStop(0,col);g.addColorStop(.34,col+'93');g.addColorStop(1,col+'00')
      c.globalAlpha=a;spot(x,y,s,g);c.globalAlpha=1
    }
    function ring(x,y,r,col,line){
      c.lineWidth=line;c.strokeStyle=col
      c.beginPath();c.arc(x,y,r,0,tau);c.stroke()
    }
    function stroke(p,col,size,alpha=1){
      c.globalAlpha=alpha;c.lineWidth=size;c.strokeStyle=col;c.stroke(p);c.globalAlpha=1
    }
    function binding(){
      const start=ny+88*dy
      const top=at[0],bottom=at[1]
      const light=c.createLinearGradient(px-13*dx,0,px+16*dx,0)
      light.addColorStop(0,'#4e1206');light.addColorStop(.25,'#ee8c43');light.addColorStop(.37,'#a5160a')
      light.addColorStop(.62,'#4e0f07');light.addColorStop(.81,'#e35328');light.addColorStop(1,'#9a2a13')
      for(let k=0;k<4;k++){
        const p=new Path2D()
        p.moveTo(px+(k-4)*3.7*dx,start-k*.53*dy)
        p.quadraticCurveTo(px-6*dx,top-5*dy,px+(k-4)*1.5*dx,top+4*dy)
        p.lineTo(px+(k-4)*1.3*dx,bottom-3*dy)
        p.quadraticCurveTo(px,bottom+12*dy,px+(k+1)*2*dx,bottom-3*dy)
        p.lineTo(px+(k+1)*1.48*dx,top)
        p.quadraticCurveTo(px+8*dx,top-12*dy,px+(k+2)*2*dx,start-2*dy)
        stroke(p,'#230c08',2.6*dx,.89);stroke(p,light,1.49*dx,.94)
      }
      for(const y of at){
        for(let i=-3;i<=3;i++){
          const p=new Path2D(),v=y+i*2.4*dy
          p.moveTo(px-7*dx,v);p.quadraticCurveTo(px,v+2.5*dy,px+8.5*dx,v-1.75*dy)
          stroke(p,'#35100a',3.1*dy)
          stroke(p,i===-3||i===3?'#deb474':light,1.74*dy)
        }
      }
    }
    function drawString(j,e,i,guide,t,still){
      const inner=!j, y=end[j],x=X(982)
      const on=e>.012&&course(i)===j, hint=course(guide)===j
      const k=stops[finger(i)], ky=stringY(j,k)
      const wd=Math.max(inner?3.3:2.15,(inner?1.52:1.24)/scale)
      const flex=finger(i)&&e&&!still?-(inner?3:5)*e:0
      const amp=on&&!still?e*Math.sin(t*47+j)*3.55:0
      const p=new Path2D()
      p.moveTo(-44,at[j]-(inner?40:76)*dy)
      p.lineTo(px,at[j]);p.lineTo(k,ky+flex)
      p.bezierCurveTo(k+(x-k)*.33,ky+(y-ky)*.33+amp+flex*.56,x-(x-k)*.33,y-(y-ky)*.33-amp*.65,x,y)
      p.lineTo(X(1166),Y(inner?211:222))
      c.save();c.translate(1.4,3.5)
      stroke(p,'#080c0a',wd+2,.54);c.restore()
      stroke(p,'#24160d',wd+1.33)
      const wire=c.createLinearGradient(-16,0,X(1166),0)
      const cols=inner?['#957658','#feeabf','#ffecc5','#b3ab94','#ffffe9','#dac69a','#ae8661','#fff0c1','#9c794d']:
        ['#cfb682','#fff9e8','#ffde92','#f6ce91','#fff2bd','#f6debe','#bf9a68','#ffebba','#bb8550']
      cols.forEach((s,i)=>wire.addColorStop(i/(cols.length-1),s))
      stroke(p,wire,wd,.97)
      c.save();c.translate(0,-wd*.23)
      stroke(p,'#fff9df',wd*.3,.82);c.restore()
      if(on||hint){
        const highlight=on?k:stops[finger(guide)]
        const line=new Path2D()
        line.moveTo(highlight,stringY(j,highlight)+(on?flex:0))
        line.quadraticCurveTo((x+highlight)*.5,(stringY(j,highlight)+y)*.5+amp*.67,x,y)
        const col=on?gold:jade
        const strength=on?Math.max(e,hint?.39:0):.82
        stroke(line,col,wd*5,.11*strength)
        stroke(line,col,wd*2,.44*strength)
        stroke(line,on?'#ffecad':'#c4fff4',wd,Math.min(1,strength+.17))
      }
    }
    function marker(i,hint,e,t){
      const {x,y}=points[i],s=radius,pulse=.5+.5*Math.sin(t*4.7)
      glow(x,y,4.5*s,gold,.44)
      ring(x,y,s*1.45,'#875021',s*.34)
      ring(x,y,s*1.44,'#ffe6a2',s*.19)
      spot(x,y,s*1.08,'#582e12')
      spot(x,y,s*.88,'#fff6d1')
      if(e>.02){
        glow(x,y,s*5.3,gold,e*.95)
        c.globalAlpha=e
        ring(x,y,s*(2.25+.34*pulse),'#ffce69',s*.34)
        spot(x,y,s*1.11,'#fffdeb')
        c.globalAlpha=1
      }
      if(hint){
        const r=s*(3.15+.33*pulse)
        glow(x,y,s*5.7,jade,.78)
        ring(x,y,r,'#073e37',s*.66)
        ring(x,y,r,'#70ffe2',s*.39)
        ring(x,y,r*.77,'#ccfff3',s*.11)
        spot(x,y,s*1.14,e>.03?'#fff2bd':'#d9fff3')
      }
    }
    function draw({time,dt,still,notes,active,guide,held,position}){
      if(!w||!h)return
      const e=active<0?0:held?1:notes[active]
      const t=still?0:time
      const j=course(active)
      if(!still){
        const step=clamp(dt,0,.047)
        if(e>.018)phase+=step*(3.48+.64*e)
        pressure+=((j===1?1:-1)*e-pressure)*step*16
        const drag=position&&held?(position.y-.5)*.8:0
        const goal=e>.018?Math.sin(phase)*e+drag:0
        travel+=(clamp(goal,-1,1)-travel)*step*13
      }
      c.save()
      c.scale(scale,scale)
      c.imageSmoothingQuality='medium'
      c.lineJoin=c.lineCap='round'
      c.drawImage(resonator,X(786),Y(-20),438*r,422*r)
      c.drawImage(neck,-90*dx,ny-4*dy,962*dx,210*dy)
      drawString(0,e,active,guide,t,still)
      // The bow hair sits between the two strings. Its stave passes in front of both.
      const shift=still?0:pressure
      const tilt=.052+shift*.013
      const xbow=X(863)+shift*5*r, tip=H*(.063+(still?0:.232*travel))
      const topX=xbow+(Y(215)-tip)*Math.tan(tilt)
      function drawBow(wood){
        c.save();c.translate(topX,tip);c.rotate(tilt);c.scale(r,r)
        if(wood){
          c.beginPath();c.rect(-124,87,99,958);c.clip()
        }
        c.drawImage(arch,-124,-20,160,1060)
        c.restore()
      }
      drawBow(false)
      drawString(1,e,active,guide,t,still)
      drawBow(true)
      binding()
      if(e>.035){
        const y=stringY(j,xbow)
        const x=xbow+(Y(215)-y)*Math.tan(tilt)
        glow(x,y,38*r,gold,e*.9)
        spot(x,y,r*3.1,'#ffffd8')
        if(!still)for(let n=0;n<9;n++){
          const u=(n*.423+t*.85)%1,sp=u*37*r
          const ax=x-sp*(.64+.42*Math.sin(n*3.5)),ay=y-sp*Math.cos(n*1.48)
          c.globalAlpha=e*(1-u)
          spot(ax,ay,r*(.84+u*.87),'#fff0ad')
        }
        c.globalAlpha=1
      }
      for(let i=0;i<5;i++)marker(i,i===guide,i===active?e:notes[i]*.58,t)
      c.restore()
    }
    return {resize,draw,hit}
  }
  bank.rain.assets=()=>[body,rod,bow]
})()
