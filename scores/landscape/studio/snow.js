(() => {
  'use strict';
  const key = 'snow';
  const {PI, cos, sin, min, max, sqrt, abs} = Math;
  const TAU = 2 * PI;
  const clamp = (a, lo = 0, hi = 1) => min(hi, max(lo, a));
  const mix = (a, b, f) => a + (b - a) * f;

  function create({ctx}) {
    // Paint the instrument once. Only the five sounding strings and their reflections move.
    let c, frame, w, scale, seed, pointSize, strings = [];
    const rnd = () => ((seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0) / 4294967296);
    const stops = (g, colors) => {
      colors.forEach((color, i) => Array.isArray(color) ?
        g.addColorStop(color[0], color[1]) : g.addColorStop(i / (colors.length - 1), color));
      return g;
    };
    const grad = (x, y, X, Y, ...colors) => stops(c.createLinearGradient(x, y, X, Y), colors);
    const radial = (x, y, r, ...colors) => stops(c.createRadialGradient(x, y, 0, x, y, r), colors);
    function fill(d, color) {
      c.fillStyle = color;
      c.fill(typeof d === 'string' ? new Path2D(d) : d);
    }
    function stroke(d, color, size = 1) {
      c.strokeStyle = color;
      c.lineWidth = size;
      c.stroke(typeof d === 'string' ? new Path2D(d) : d);
    }
    function line(x, y, X, Y, color, size = 1) {
      c.strokeStyle = color;
      c.lineWidth = size;
      c.beginPath();
      c.moveTo(x, y);
      c.lineTo(X, Y);
      c.stroke();
    }
    function spot(x, y, rx, ry, color) {
      c.fillStyle = color;
      c.beginPath();
      c.ellipse(x, y, rx, ry, 0, 0, TAU);
      c.fill();
    }
    // Unit circle compressed only after the radial gradient has been defined.
    function light(x, y, rx, ry, ...colors) {
      c.save();
      c.translate(x, y);
      c.scale(rx, ry);
      c.fillStyle = radial(0, 0, 1, ...colors);
      c.fillRect(-1, -1, 2, 2);
      c.restore();
    }
    function arc(x, y, r, color, size, start = 0, end = TAU) {
      c.beginPath();
      c.arc(x, y, r, start, end);
      c.strokeStyle = color;
      c.lineWidth = size;
      c.stroke();
    }
    function makeString(x, y, X, Y, width, focus, green = false) {
      const str = {x, y, X, Y, width, focus, green, energy: 0, age: 10, down: false};
      str.shade = green ? '#061e19' : '#492514';
      str.glint = grad(x, y, X, Y, ...(green ?
        ['#76c295', '#208a6a', '#56b490', '#87deab', '#329a78', '#247a5f', '#9ec496'] :
        ['#d6b17f', '#e5cca8', '#c5a675', '#ffefc0', '#dcb479', '#e9c896', '#e8d4b1']));
      str.silk = grad(x, y, X, Y, ...(green ?
        ['#c2efd8', '#5ce6bd', '#ceffe2', '#6deaba', '#95f4cd'] :
        ['#fff4db', '#fffff7', '#ffeac5', '#fffbe5', '#fff2db']));
      strings.push(str);
    }

        // Seven strings, without frets. Longyin on the left, Yueshan on the right.
    // Coordinates are laid out before projecting the larger, nearer head of the qin.
    const heel = .013, nut = .932;
    const hui = [1/8, 1/6, 1/5, 1/4, 1/3, 2/5, 1/2, 3/5, 2/3, 3/4, 4/5, 5/6, 7/8];
    let depth, half, shear, tailX, headX, midway, tilt;
    const course = (t, i) => (.415+.174*t)*(i-3)/3;
    const shrink = t => 1/(1 + depth*(1-t));
    function at(t, f, z = 0) {
      const p = shrink(t), u = t*p;
      const dy = p*half*f;
      return [mix(tailX,headX,u)+dy*shear+.135*z, 125 - 36*tilt + (7+49*tilt)*u + dy + z];
    }
    function outline() {
      const d = new Path2D();
      const p = at;
      const edge = [
        [.001,.646,.002,.695,.009,.699],
        [.016,.714,.022,.684,.03,.685],
        [.063,.679,.147,.755,.182,.746],
        [.205,.744,.211,.735,.219,.723],
        [.241,.687,.27,.696,.283,.709],
        [.306,.734,.311,.816,.336,.833],
        [.402,.857,.627,.964,.684,.974],
        [.717,.981,.726,.968,.750,.889],
        [.765,.844,.775,.805,.803,.804],
        [.846,.777,.859,.954,.876,.986],
        [.9,1.039,.959,.927,.98,.949],
        [.991,.971,1,.939,1,.878]
      ];
      d.moveTo(...p(.001,-.646));
      for(const [a,b,h,j,k,l] of edge) d.bezierCurveTo(...p(a,-b),...p(h,-j),...p(k,-l));
      d.bezierCurveTo(...p(1.002,-.314),...p(1.002,.314),...p(1,.878));
      for(let i=edge.length-1; i>=0; i--) {
        const [u,v,m,n] = edge[i], [a,b] = edge[i-1]?.slice(4) || [.001,.646];
        d.bezierCurveTo(...p(m,n),...p(u,v),...p(a,b));
      }
      d.bezierCurveTo(...p(-.002,.3),...p(-.002,-.3),...p(.001,-.646));
      return d;
    }

    // Antique lacquer, drawn in low layers. The grain underneath is broken by transverse
    // "snake's belly" checking and tiny islands of vermilion through the dark finish.
    function lacquer(d) {
      c.save();
      c.clip(d);
      c.fillStyle = grad(0,17,0,244,'#1a1518','#692923','#662520','#461819','#39151a','#561e1c','#371518','#1b1114','#070d10');
      c.fillRect(0,0,w,300);
      light(.265*w,102,.31*w,126,'#b3412d80','#a9372050','#76231600');
      light(.668*w,126,.38*w,158,'#1d0c147d','#1c0f1700');
      light(.94*w,89,.212*w,140,'#b2382d71','#971a1600');
      for (let k=0;k<123;k++) {
        const x = rnd()*w, y = 25+rnd()*212;
        const length = min(109,w*.085)*rnd()+8;
        light(x,y,length,3+rnd()*24,rnd()>.52?'#d449222f':'#09081537','#34121700');
      }
      for (let k=0;k<730;k++) {
        const x = rnd()*w, y = 23+rnd()*210;
        line(x,y,x+53*rnd(),y+1.5*rnd()-.75,rnd()>.4?'#e8894110':'#03000221',rnd()*.64+.31);
      }
      const crack = new Path2D();
      for (let x = 2; x < .96*w; x += 2+21*rnd()) {
        const [u,a] = [rnd(), rnd()];
        let y = 11+126*a, xx = x, end = 132+122*u;
        if(rnd()>.65){y += 97;end = 272}
        const t = .117*(rnd()*2-1);
        crack.moveTo(x,y);
        while(y < end) {
          const l = 1+6*rnd();
          xx += .78*(rnd()*2-1)+l*t;
          y += l;
          crack.lineTo(xx,y);
          if (rnd() < .048) {
            const side = rnd()>.5? 1 : -1;
            crack.lineTo(xx+3*rnd()*side,y+4);
            crack.lineTo(xx+(2+8*rnd())*side,y+5+rnd()*7);
            crack.moveTo(xx,y);
          }
        }
      }
      c.save();c.translate(.61,0);stroke(crack,'#f997572b',.56);c.restore();
      stroke(crack,'#06020675',.61);
      for (let i=0; i<4250; i++) {
        c.fillStyle = rnd()>.52?'#ecc08027':'#0d00043a';
        c.fillRect(w*rnd(),22+rnd()*223,.47+.98*rnd(),.44+rnd()*.82);
      }
      // The outer bevel gathers the warm light into a narrow, curved reflection.
      for (let i=1; i<=20; i++) {
        c.save();c.translate(.14,-i*.55);
        stroke(d,'#06061612',i*.93);
        c.restore();
        c.save();c.translate(.35,i*.54);
        stroke(d,i<9?'#ffdbc518':'#ffad8106',i*.88);
        c.restore();
      }
      c.save();c.translate(.8,1.15);stroke(d,'#ffd69443',.86);c.restore();
      for (const [t,v,r] of [[.08,-.66,.089],[.185,-.68,.064],[.312,-.71,.062],
        [.49,-.81,.145],[.679,-.883,.103],[.78,-.758,.069],[.876,-.91,.048]]) {
        const [x,y] = at(t,v);
        light(x,y,r*w,15,'#fff2c580','#ffac7235','#ffd79400');
      }
      light(.298*w,91,.236*w,86,'#ffeac129','#ffb79000');
      c.restore();
      stroke(d,grad(0,0,w,0,'#a46949','#dfa667','#5d3029','#ad6646','#783528','#ad6348','#49201d'),1.22);
    }

    function shell(d) {
      c.save();
      c.translate(5,29);
      c.shadowColor='#000000ad';
      c.shadowBlur=12*scale;
      fill(d,'#0000001d');
      c.restore();
      const side = grad(0,0,w,0,'#421717','#171417','#44211c','#1a1211','#300e13','#170e10','#281415','#3a1914','#100d10');
      for (let z=22; z>=0; z--) {
        c.save(); c.translate(z*.22,z);
        fill(d,z>18?'#0c090a':z===17?'#7a3a27':side);
        stroke(d,z<6?'#0b031071':z>12?'#01000344':'#e0613020',2.5);
        c.restore();
      }
      c.save(); c.translate(3.4,15);
      stroke(d,grad(0,0,w,0,'#4f2118','#ca7d535d','#733e26a1','#371812','#98594491','#321611'),1.16);
      c.restore();
      lacquer(d);
    }

    function silk() {
      const [ax,ay] = at(.943,.64,25);
      c.save(); c.translate(ax,ay);
      const radius = clamp(w/840,.795,1.1);
      c.scale(radius,1);
      // The seven braided loops fall in a bundle under the head.
      for(let k=0;k<7;k++) {
        c.save(); c.translate(20-k*5.4,-k*4);
        const p = new Path2D();
        p.moveTo(0,-14);
        p.bezierCurveTo(10,14,12,53+k*4,-29+k*4.5,56+k*4);
        stroke(p,'#0d1210',4.6);
        stroke(p,k%2?'#91b8a6':'#397e72',2.8);
        stroke(p,'#e0e6bf95',.72);
        c.restore();
      }
      c.translate(-14,55);
      c.rotate(.062);
      for (let i=0;i<123;i++) {
        const p = new Path2D();
        const y = (rnd()-.5)*7, q = (rnd()-.5)*16;
        p.moveTo(-13,y);
        p.bezierCurveTo(-76,q+7,-83,4+q,-158+rnd()*45,1.2*q-13+14*rnd());
        stroke(p,['#4b0b10','#891618','#d8522c','#88221a','#ffb95b','#48241a','#e27b40','#b6341e'][i%8],
          1.18-.008*i);
      }
      const brass = grad(0,-7,0,7,'#f6d388','#91612d','#f4c67a','#7e3f1c','#371a0f');
      fill('M-37 -9 Q-21 -3 -8 -5 L-8 7 Q-20 7 -35 13Z',brass);
      for (let x=-34;x<-15;x+=3.65) line(x,-6,x+1,9,'#36180a99',1.26);
      spot(-12,1,10.5,10.5,radial(-14,-2,12,'#fffeef','#99c6ac','#416f63','#153a32'));
      spot(-15,-3,1.41,1.41,'#fff9dc');
      spot(-1,0,3.72,4.2,brass);
      c.restore();
    }

    function feet() {
      const [ax,ay] = at(.276,.45,13);
      c.save(); c.translate(ax,ay);
      c.transform(.9,0,.071,1,0,0);
      const b = grad(-13,0,13,0,'#1c100c','#c88e58','#61362e','#241211','#0f0807','#271919');
      const stone = grad(-14,0,14,0,'#284f44','#779b86','#afc6a8','#507769','#1a3835','#466356');
      fill('M-10 -22L-13 19Q-14 25 -9 28L9 28Q14 27 13 19L10 -22',b);
      spot(0,25,12,4,'#0d0e0b');
      for(const y of [4,7,10,19]) line(-11,y,11,y,'#070608',1.63);
      fill('M-14 9L14 9L12 19L-12 19Z',stone);
      line(-12,10,12,10,'#decf95',.75);
      line(-12,19,12,19,'#e7bd71',.69);
      c.restore();
      silk();
    }

    // A single ink-like gold landscape along the near rim. Pairs of dry strokes
    // break up the ridges, then a wash of thin, almost white shell falls over them.
    function frost() {
      c.save();
      const [x,y]=at(.564,.702);
      c.translate(x,y);c.scale(w/1000,1-.2*tilt);c.rotate(.065+.071*tilt);
      const far='M-193 -1 L-157 -4 L-144 -6 L-135 -5 L-128 -9 L-109 -12 L-103 -15 L-84 -8 L-71 -9 L-53 -2 L-39 -4 L-19 -1 L31 -3 L41 -7 L51 -8 L59 -13 L66 -10 L78 -12 L88 -9 L99 -11 L115 -4 L126 -6 L149 1';
      const near='M-162 3 L-139 1 L-121 -4 L-115 -3 L-103 -8 L-92 -6 L-80 -9 L-71 -14 L-59 -9 L-52 -10 L-31 -4 L-22 -3 L-16 -7 L-7 -4 L4 -4 L19 0 L37 -1 L60 -4 L78 -6 L89 -4 L101 0 L108 -3 L120 -1 L141 4';
      fill(far,grad(0,-16,0,2,'#e7cb99d9','#c4774287','#7a371900'));
      fill(near,grad(0,-10,0,4,'#795434','#451e1c','#231018'));
      stroke(far,'#e0aa69cc',.81);
      stroke(near,'#f6cf87d4',.89);
      for(const [x0,y0,k] of [[-103,-15,1],[-71,-14,1.12],[59,-13,.84],[78,-6,.84],[-16,-7,.63]]) {
        for(let j=0; j<11; j++) {
          const xx=x0+j*1.2, yy=y0+j*.39;
          line(xx,yy,xx+8*rnd(),yy+(3+6*rnd())*k,'#d4a3606e',.72);
        }
      }
      for(let i=0; i<45; i++) {
        const rx=rnd()*245-121;
        const ry=2+5*rnd();
        line(rx,ry,rx+4+rnd()*23,ry,'#f9df9665',.36+.24*rnd());
      }
      spot(18,-11,4.22*clamp(1020/w,.75,1.52),4.22,grad(17,-16,19,-7,'#fff3c0','#be9257'));
      stroke('M-10 4Q-3 8 6 4M-6 4L-4 1L1 1L3 4 M-4 1L-8 -2 M-8 -2L-9 3',
        '#f3d89cca',.85);
      c.restore();
      c.save();
      const [bx,by] = at(.158,.561);
      c.translate(bx,by);c.scale(w/1000,.8);c.rotate(.07*tilt);
      stroke('M-63 3L-49 2L-36 -2L-32 0L-20 -5L-13 -4L-2 0L21 4L32 3L39 5 M-42 7L20 7M-10 10L28 10',
        '#d5a16e99',.9);
      for(const [t,h] of [[-32,10],[-24,14],[-21,10],[-14,13],[-7,8]]) {
        line(t,0,t,-h,'#eab463b2',.82);
        for(let i=1;i<5;i++) line(t,-h+h*i*.15,t+(i%2?i:-i),-h+h*i*.15+1,'#eab463b0',1);
      }
      c.restore();
    }

    function fittings() {
      // Cap of the tail and its paired folded corners.
      for (const [t,f,h,b] of [[heel,.575,1,6],[nut,.719,7,13]]) {
        const [x,y] = at(t,0,-h), radius = half*f*shrink(t);
        c.save();c.transform(1,0,shear,1,x,y);
        const g = grad(-b,0,b,0,'#231017','#733223','#b8865c','#44261f','#180e11','#47312b','#1a0e0c');
        const d = new Path2D();
        d.roundRect(-b,-radius,2*b,2*radius,3);
        fill(d,g); stroke(d,'#0b0807',1.4);
        line(-b+.8,-radius+2,-b+.8,radius-2,'#e1bb80a8',1);
        line(-b*.32,-radius+1,-b*.32,radius-1,'#fbd6a3bd',.9);
        if (t===nut) {
          c.fillStyle = grad(0,-radius,0,radius,'#b58353','#341915','#724738','#1d0f0c');
          c.fillRect(4,-radius+6,10,2*radius-12);
          for (const q of [3,14]) line(q,-radius+6,q,radius-6,'#b98653',.8);
          for(const a of [-radius+5,radius-5]) {
            spot(-4,a,2.8,2.8,'#231511');
            spot(-4,a,1.6,1.6,'#c28b51');
          }
        }
        c.restore();
      }
      // The shell discs are harmonic nodes, measured from Yueshan, independent of the play lights.
      hui.forEach((ratio,i) => {
        const t=mix(nut,heel,ratio);
        const [x,y] = at(t,course(t,0)-.135);
        const r=(i===6?5.23:3.5)*shrink(t)*clamp(1/scale, .93,1.2);
        spot(x,y,r+.64,r+.5,'#150b07');
        spot(x,y,r,r*.92,grad(x-r,y-r,x+r,y+r,'#9a9b84','#fff1ca','#c5dbcf','#fad7b2','#927e6a'));
        spot(x-r*.26,y-r*.36,.38*r,.3*r,'#fff8dbcc');
        if(i===6) midway = {x,y,r};
      });
    }

    const aim = i => .144 + .161*i;
    function paint() {
      const wide = clamp((w-565)/760);
      tilt = clamp((900-w)/320);
      depth = mix(.55,.16,wide)-.154*tilt;
      half = mix(109,99,wide)-19*tilt;
      shear = -.147;
      tailX = .019*w+8;
      headX = .981*w-17;
      const d = outline();
      feet();
      shell(d);
      c.save();
      c.clip(d);
      frost();
      c.restore();
      fittings();
      for (let i=0; i<7; i++) {
        const [x,y] = at(heel,course(heel,i),-1);
        const [X,Y] = at(nut,course(nut,i),-7);
        const b=(2.13-.132*i)*clamp(1/scale,.94,1.45);
        // Shadows follow the shallow arch of the board. Only strings III–VII sound here.
        line(x+3,y+3,X+2,Y+9,'#0901065a',b+2.3);
        line(x,y+2,X,Y+7,'#0901069a',b+.24);
        line(x-6,y+1,x,y,'#dfba83',b*.88);
        spot(X+10,Y+2,3.5,3.5,'#23100d');
        spot(X+10,Y+2,2.39,2.39,'#060405');
        line(X-1,Y,X+10,Y+2,'#ffdeb0',b);
        for(let j=0;j<4;j++) line(X-15+j*2,Y-1.8,X-16+j*2,Y+1.95,'#e7c894',1.44);
        if(i<2){
          line(x,y,X,Y,'#2e1916',b+1.3);
          line(x,y,X,Y,'#ad8d72',b);
          line(x,y-.37,X,Y-.55,'#d9c5a899',b*.4);
        } else {
          makeString(x,y,X,Y,b,(w*aim(i-2)-x)/(X-x));
        }
      }
    }

    function sustain(s, {still, time}) {
      // At the octave, a held light meets the string at the projected position of hui no. 7.
      const k = still ? 1 : clamp((s.age-.20)*4.4);
      if (!k) return;
      const {x,y,r} = midway;
      const u = shrink((heel+nut)*.5)*(.5/shrink(nut));
      const ax = mix(s.x,s.X,u), ay = mix(s.y,s.Y,u);
      const f = still ? 0 : sin(4.5*time);
      c.globalAlpha = k;
      light(x,y,r*3,r*3,'#ffffb4ee','#ffb23b66','#f7bc4000');
      arc(x,y,r*1.65,'#fff1a8aa',1.37);
      const a = pointSize;
      light(ax,ay,a*6.5,a*6.5,'#ffffbae6','#fce06d73','#f3b83c00');
      arc(ax,ay,a*(2.62+f*.34),'#ffec99',1.23);
      spot(ax,ay,1.98,1.98,'#ffe6a7');
      c.globalAlpha = 1;
    }

    function locate(x,y) {
      // Widen the targets around the staggered lights for fingertips. In the narrow
      // plucking strip by the nut, every string can still be played individually.
      const u = x/w;
      if (u<.049 || u>.9) return -1;
      const a = strings[0], b = strings[4];
      const top = mix(a.y,a.Y,(x-a.x)/(a.X-a.x));
      const bottom = mix(b.y,b.Y,(x-b.x)/(b.X-b.x));
      const step = (bottom-top)/4;
      if (y < top-max(28,step*1.49,13/scale) || y > bottom+max(20,step,14/scale)) return -1;
      const fy = (y-top)/step;
      const fx = (u-aim(0))/.161;
      const amount = clamp(.956-scale*.094,.84,.918)*clamp((.864-u)/.058);
      return clamp(Math.round(mix(fy,fx,amount)),0,4);
    }

    function resize(width, height, dpr = 1) {
      if (!(height > 0 && width > 0)) return;
      scale = height / 300;
      w = width / scale;
      pointSize = clamp(2.95 / scale, 2.8, 5.4);
      strings = [];
      seed = 811;
      frame ||= document.createElement('canvas');
      const k = min(max(1.45, dpr), 3, 2600 / width, 1050 / height);
      frame.width = max(1, Math.round(width * k));
      frame.height = max(1, Math.round(height * k));
      c = frame.getContext('2d');
      c.scale(frame.width / w, frame.height / 300);
      c.lineJoin = c.lineCap = 'round';
      paint();
      c = ctx;
    }

    function beacon(x, y, hint, on, t, still) {
      const r = pointSize;
      const pulse = still ? 0 : sin(t * 3.35);
      if (hint) {
        const u = r * (3.8 + .24 * pulse);
        light(x, y, 2.25 * u, 2.25 * u, '#9efffaee', '#18e7c073', '#009a8500');
        spot(x, y, u, u, '#03484489');
        arc(x, y, u, '#09463ee5', r * .97);
        arc(x, y, u, '#81ffdf', r * .61);
        const phase = still ? -.91 : t * 1.8;
        arc(x, y, 1.29 * u, '#72ffdfa4', r * .26, phase, phase + 1.85);
        arc(x, y, 1.29 * u, '#72ffdfa4', r * .26, PI + phase, PI + phase + 1.85);
        spot(x, y, r * 1.4, r * 1.4, '#d8fff4');
      }
      if (!hint || on) {
        light(x, y, r * 5.7, r * 4.6, '#ffed91ed', '#ffab363f', '#ff842100');
        spot(x, y, r * 1.37, r * 1.37, '#794719bf');
        spot(x, y, r, r, '#fff9d7');
        spot(x - r * .15, y - r * .15, r * .54, r * .54, '#ffffff');
        if (on) arc(x, y, r * 2.2, '#ffdc84', r * .44);
      }
    }
    function playString(s, i, state) {
      const {x, y, X, Y, width, focus} = s;
      const {time, dt, active, still, notes, held, guide, position} = state;
      const on = active === i && held;
      const hint = guide === i;
      const raw = clamp(notes[i]);
      if ((on && !s.down) || raw > s.energy + .075) s.age = 0;
      s.age += still ? 0 : clamp(dt, 0, .1);
      s.down = on;
      s.energy = raw;
      const e = max(on ? .59 : 0, raw);
      const contact = on && position ? clamp((position.x * w - x) / (X - x), .035, .965) : focus;
      const cx = mix(x, X, contact), cy = mix(y, Y, contact);
      const fx = mix(x, X, focus), fy = mix(y, Y, focus);
      const a = still ? 0 : (e > .01 ? sin((46 + 3 * i) * s.age) * e * 5 : 0);
      const v = new Path2D();
      v.moveTo(x, y);
      v.bezierCurveTo(mix(x,X,.32), mix(y,Y,.32) + 1.33*a,
        mix(x,X,.68), mix(y,Y,.68) + 1.33*a, X, Y);
      if (hint || e > .015) {
        if (hint) {
          stroke(v, '#04443f44', pointSize * 4.4);
          stroke(v, '#46ffdb56', pointSize * 2.9);
          stroke(v, '#c8fffeb5', pointSize * 1.35);
        }
        if (e > .015) {
          c.globalAlpha = min(1, sqrt(e) * 1.1);
          stroke(v, '#ffad2339', pointSize * 4.4);
          stroke(v, '#ffcb638c', pointSize * 2.2);
          c.globalAlpha = 1;
        }
      }
      stroke(v, s.shade, width + .92);
      stroke(v, s.glint, width);
      c.save();
      c.translate(0, -width * .24);
      stroke(v, s.silk, .46 * width);
      c.restore();
      if (hint) stroke(v, '#61ffe0', width);
      if (e > .015) {
        c.globalAlpha = sqrt(e);
        stroke(v, '#fff5ba', width);
        const b = pointSize * 6;
        light(cx, cy, b * 2.9, b * 1.12, '#fff8a6e0', '#ffc03e52', '#ffbf4e00');
        if (!still) {
          const f = min(1, s.age * 1.87);
          if (f < 1) {
            c.globalAlpha = (.97 - .96 * f) * sqrt(e);
            for (const end of [0, 1]) {
              const u = mix(contact, end, 1 - (1 - f) ** 2);
              light(mix(x, X, u), mix(y, Y, u) + 4 * a * u * (1 - u),
                b * 1.7, b * .34, '#ffffff', '#ffe78789', '#ffaf3000');
            }
            arc(cx, cy, b * (.44 + f * 1.12), '#ffe995cc', 1.34);
          }
        }
        c.globalAlpha = 1;
        if (on && position && abs(cx - fx) > pointSize * 5) {
          spot(cx, cy, pointSize, pointSize, '#ffffd0');
          arc(cx, cy, pointSize * 2.8, '#ffe895', pointSize * .46);
        }
      }
      beacon(fx, fy + 4*a*focus*(1-focus), hint, on, time, still);
      if (on) sustain(s, state);
    }
    function draw(state) {
      if (!frame) return;
      c.save();
      c.scale(scale, scale);
      c.lineCap = c.lineJoin = 'round';
      c.drawImage(frame, 0, 0, w, 300);
      for (let i = 0; i < strings.length; i++) playString(strings[i], i, state);
      c.restore();
    }
    function hit(x, y) {
      if (!strings.length || !(x >= 0 && x <= 1 && y >= 0 && y <= 1)) return -1;
      return locate(x*w, y*300);
    }
    return {resize, draw, hit, destroy() {
      if (frame) frame.width = frame.height = 0;
      frame = null;
      strings = [];
    }};
  }

  create.assets = () => [];
  (window.GuoyueInstruments ||= {})[key] = create;
})();
