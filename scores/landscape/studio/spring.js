(() => {
  'use strict';
  const key = 'spring';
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

        // A close view across the middle register, including the two adjacent courses.
    // The 8th string in standard D tuning is green, A4. Lower edge faces the player.
    function soundboard() {
      c.save();
      c.transform(1, -35/w, 0, 1, 0, 28);
      c.fillStyle = grad(0, -30, 0, 335,
        '#68422b','#be8655','#b87c4b','#d6a56e','#c79762','#ad713f','#80512f','#3c1c15');
      c.fillRect(0, -60, w, 440);
      light(.32*w, 60, .58*w, 280, '#ffcc839a', '#ffad4d2a', '#b7510600');
      const q = w / 980;
      for (let i = 0; i < 290; i++) {
        const z = i*1.38 - 40;
        const y = z + 2.6*sin(z*.13) + 1.3*sin(z*.32) + .85*rnd();
        const a = 4.2*sin(z*.087) + 2.5*sin(z*.16) + 6.2*sin(z*.043) + 5*rnd();
        const b = -6*sin(z*.083) + 10*sin(z*.022);
        const path = new Path2D();
        path.moveTo(-6, y);
        path.bezierCurveTo(245*q, y+a, 300*q, y+b, 531*q, y+a*.34);
        path.bezierCurveTo(739*q, y+a*.42, 805*q, y-a*.12, w, y+b*.41);
        const dark = rnd() < .64;
        c.globalAlpha = .043 + .15*rnd();
        stroke(path, dark?'#672c0c':'#fff6be', .43+1.41*rnd());
        c.globalAlpha *= .21;
        stroke(path, dark?'#632909':'#ffffcb', 2.5+5*rnd());
      }
      c.globalAlpha = 1;
      for (let i = 0; i < 2500; i++) {
        const x = rnd()*w, y = rnd()*380-50, d = .6 + 47*rnd()**3;
        line(x, y, x+d, y+.01*d*sin(y*.126), rnd()<.54?'#4e150c28':'#fff5c527', .27+.44*rnd());
      }
      // Slightly wandering runs in the cut of the paulownia.
      for (const [fx,fy,depth] of [[.239,71,.71],[.54,151,.53],[.454,226,.75],[.72,23,.57]]) {
        c.save();
        c.translate(fx*w,fy);c.scale(w/1000,depth);
        for(let i=-7; i<=7; i++) {
          const p = new Path2D();
          const start=2*i+rnd(),r=sin(.58*i)*2;
          p.moveTo(-157,start+r*.9);
          p.bezierCurveTo(-33,start-4,-59,start+10+r,-11,start+5+r);
          p.bezierCurveTo(36,start+1+r,64,start-1,167,start-1.5*r);
          stroke(p,grad(-151,0,145,0,'#6a280b00',i%3?'#5b230f36':'#ffe3ab3b','#6a280b00'), .55+rnd()*.8);
        }
        c.restore();
      }
      for(let i=0; i<1550; i++) {
        const x = rnd()*w, y = rnd()*340-28;
        line(x,y,x+.42+3*rnd(),y+.07,rnd()>.63?'#ffefc045':'#54220b3d',rnd()*.86+.3);
      }
      c.restore();
      c.fillStyle = grad(0, 0, w, 0, '#2b1009ad', '#72230510', '#410c020a', '#511b0c51', '#29100b8a');
      c.fillRect(0,0,w,300);
      c.fillStyle = grad(0,0,0,300, '#33190e56', '#63260400', '#51250800', '#35130778');
      c.fillRect(0,0,w,300);
    }

    function bridge(x, y, k) {
      c.save();
      c.translate(x, y);
      c.scale(k,k);
      c.transform(1,-.05,.08,1,0,0);
      // Ground contact of the two arched feet, then the shadow running towards the player.
      light(17, 44, 79, 16, '#321006a0', '#5d240c66', '#4d1c0900');
      light(29, 48, 58, 11, '#34150ea3', '#2d0f0800');
      for (const h of [-31,32]) {
        light(h+6,42,29,5.1,'#0d0906f5','#270c0793','#33120a00');
        light(h+11,38,36,11,'#2b0d0791','#3a0c0600');
      }
      const arch = new Path2D('M-9 4 Q-11 12 -15 18 Q-23 28 -38 30 L-41 33 L-42 42 L-24 43 C-21 42 -20 40 -20 37 C-19 28 -8 25 0 25 C10 25 19 30 20 37 Q20 42 23 43 L41 43 L41 34 Q40 31 37 31 Q21 29 14 17 L9 4Z');
      fill(arch,'#21100d');
      c.save(); c.translate(0, -8);
      fill(arch, grad(0,9,0,46,'#9b6745','#351c15','#995132','#d1945a','#471e10'));
      stroke(arch,'#21130e',1.4);
      c.restore();
      fill('M-42 34L-41 27L-33 23Q-14 18 -9 0L0 0L0 7L-10 16L-21 27Z',
        grad(-39,28,-11,-1,'#9c6743','#e0b477','#9c694f','#f1d398'));
      fill('M8 -1Q21 20 37 23L41 27L41 34L12 23Z',
        grad(13,0,39,28,'#563324','#82533b','#b18664'));
      fill(arch, grad(-38,7,33,42,'#4b2820','#674030','#301b17','#522a20','#1a0e0d'));
      stroke(arch,'#211111',1.15);
      c.save(); c.clip(arch);
      for (let j=0; j<72; j++) {
        const a = rnd()*89-45, b = rnd()*50;
        line(a,b,a+12,b-1.5,rnd()>.5?'#ffcca01f':'#11030438',.55+rnd()*.63);
      }
      c.restore();
      stroke('M-41 35L-38 31 Q-16 28 -9 5', '#dea86d', 1.14);
      stroke('M-41 27 Q-19 24 -9 0 M11 2 Q21 22 38 24', '#ffdb96aa', .82);
      stroke('M-21 42 C-20 20 19 17 22 42', '#af6c47', 1);
      stroke('M-17 32 Q-11 25 0 25 Q12 25 17 32', '#efbf80af', .8);
      stroke('M-38 38L-29 38M28 38L37 38', '#f4d9a5a4', .85);
      // Narrow slotted bone saddle, with the dark front bevel inset into the hardwood.
      fill('M-9 1 Q-9 -3 -6 -3 L6 -3 Q9 -3 9 1 L8 8 L-8 8Z',
        grad(-10,0,9,8,'#a37a4d','#f6dbac','#ffe8b9','#b8915e'));
      fill('M-9 2L-7 1L8 1L9 3L9 8L-9 8Z',
        grad(0,1,0,8,'#fff3d4','#d7b987','#ae7e56'));
      line(-7,8,7,8,'#4e2b19',.9);
      line(-7,1,7,1,'#fff7ce',1);
      // A small gilded openwork leaf.
      fill('M0 11 Q-6 16 0 21 Q6 16 0 11', grad(-2,11,1,19,'#f3d197','#c88942','#fae2a3'));
      stroke('M-8 17Q-6 21 -2 20 M8 17 Q6 21 2 20 M0 14L0 18','#dea961',.85);
      line(0,14,0,18,'#67422e',.65);
      c.restore();
    }

    // Spring inlay. The bird, petals and leaves are placed in the plane of the lid.
    function blossom(x, y, k, rot) {
      c.save(); c.translate(x,y); c.rotate(rot); c.scale(k,k);
      const d = 'M0 1 C-7 -5 -11 -10 -8 -18 Q-3 -22 0 -18 C4 -22 10 -19 9 -12 Q8 -4 0 1';
      for(let i=0; i<5; i++) {
        c.save();
        c.rotate(i*TAU/5+.17*rnd());
        c.scale(.9+rnd()*.3,.88+rnd()*.35);
        fill(d,grad(-6,1,4,-18,'#9d3533','#d96753','#ffb291','#ffe7c8','#fffae6'));
        stroke(d,'#d39858',.78);
        for (let j=-2;j<=2;j++) line(0,0,j*2.35,-13,'#ffd98891',.57);
        c.restore();
      }
      spot(0,0,4,4,'#be6b2c');
      for(let i=0;i<18;i++) {
        const a = i*2.4, r=3+rnd()*5.24;
        line(0,0,cos(a)*r,sin(a)*r,'#ffe08a',.6);
        spot(cos(a)*r,sin(a)*r,.97,.97,'#fff0be');
      }
      c.restore();
    }
    function leaf(x,y,k,a) {
      c.save(); c.translate(x,y); c.rotate(a); c.scale(k,k);
      let d = 'M0 0 C3 -14 7 -25 -3 -40 Q-20 -9 0 0Z';
      fill(d,grad(-6,-4,1,-36,'#13665b','#5caa8c','#9ecdb3','#f3dc98'));
      fill('M0 0 Q-11 -23 -3 -40 Q-23 -10 0 0','#135650aa');
      stroke(d,'#e8bb72',.87);
      stroke('M0 0 Q-10 -24 -3 -39','#ffecbc',.69);
      for(let i=0;i<6;i++) line(-4,-4*i-4,1,-5*i-8,'#fff9c777',.61);
      c.restore();
    }
    function swallow() {
      c.save();
      const upper = 'M43 76 C36 51 46 29 87 11 Q75 26 74 35 L70 39 L71 41 L65 47 L67 49 L63 55 Q64 61 71 67Z';
      const tail = 'M81 69 Q103 68 136 46 C128 58 115 66 107 73 C112 80 129 95 135 105 Q109 85 78 80Z';
      const body = 'M10 92 L24 83 C25 73 35 67 48 68 Q70 62 96 74 C85 79 66 92 43 92 Q32 93 24 88Z';
      const lower = 'M42 79 Q47 69 59 72 C77 75 77 100 107 117 Q85 114 71 106 L68 101 L64 101 L59 96 L55 95Z';
      fill(upper,grad(61,16,51,66,'#97cbc2','#277377','#183c53','#254746','#77a897'));
      stroke(upper,'#e9c386',1.13);
      c.save(); c.clip(new Path2D(upper));
      for(let j=0; j<7; j++) {
        c.save(); c.translate(j*2.56,j*2.7);
        stroke('M39 63Q41 38 83 14','#b8f1dd89',.8);
        stroke('M39 64Q41 39 83 14','#0f273ab0',1.36);
        c.restore();
      }
      for(let i=0;i<55;i++) {
        const x = 40+24*rnd(), y = 50+19*rnd();
        line(x,y,x+1,y+3,'#9dc6a55e',.91);
      }
      c.restore();
      fill(tail,grad(98,52,103,91,'#adcab7','#37636c','#122934','#416f70','#b6e5cc'));
      stroke(tail,'#ecc786',.96);
      stroke('M86 71Q111 67 129 53 M84 76Q113 81 128 98 M96 75L104 74','#f6dc9f9d',.78);
      fill(body,grad(41,66,45,91,'#0f2737','#1c515e','#276061','#cee2bf','#fff5e0','#f4c78c'));
      stroke(body,'#ecc286',1.13);
      fill('M12 91L25 84L25 88Z','#ffdb9d');
      fill('M23 83 Q40 80 43 91 Q27 91 24 88Z',grad(27,81,35,91,'#ffad62','#ca5229','#933222'));
      stroke('M25 77Q32 67 47 70 M42 91Q57 96 75 81','#ffeabb',.98);
      spot(31.6,78,2.55,2.55,'#f8d291');spot(31.6,78,1.67,1.67,'#101a16');
      spot(31,77.2,.6,.6,'#ffffff');
      fill(lower,grad(49,71,97,114,'#69ad9b','#215b66','#18354d','#509491','#b7dcc5'));
      stroke(lower,'#f7dc9f',1.1);
      c.save();c.clip(new Path2D(lower));
      for(let j=0;j<7;j++) {
        c.save(); c.translate(-j*3.12, j*1.04);
        stroke('M65 78Q82 106 104 116','#c2e4cfa3',.83);
        stroke('M65 80Q82 108 104 116','#072635aa',1.45);
        c.restore();
      }
      for(let i=0;i<41;i++) {
        const x = 45+22*rnd(), y = 71+21*rnd();
        line(x,y,x+2,y+2,'#f2d8835f',.82);
      }
      c.restore();
      c.restore();
    }

    function lid(x,shear) {
      c.save();
      c.transform(1, 0, shear, 1, x-150*shear,0);
      light(5,145,52,380,'#1d0805be','#3b180900');
      const a = w-x+abs(160*shear)+10;
      // The fixed bridge and the narrow channel between it and the tuning box.
      c.fillStyle = grad(-9,0,21,0,
        '#291916','#583526','#cf9e6e','#764836','#391c15','#22140f','#311916','#522d1c','#1f1010');
      c.fillRect(-9, -1, 33, 302);
      line(-8,-4,-8,304,'#150b0c',1.32);
      line(-6,-4,-6,304,'#f7c8858a',.97);
      line(-2,-4,-2,304,'#ffdea8',1.42);
      line(.7,-4,.7,304,'#c88c62aa',1);
      c.fillStyle = grad(22,-40,a*.82,321,
        '#331911','#884131','#59231c','#3e1917','#241313','#532016','#281816');
      c.fillRect(19, -1, a, 302);
      for(let i=0; i<480; i++) {
        const xx = 20 + a*rnd(), yy = -90 + rnd()*391;
        line(xx,yy,xx+2.4*rnd(),yy+rnd()*137, rnd()>.5?'#d399661d':'#15020239',.55+rnd()*.62);
      }
      const gold = grad(0,0,0,300,'#9b5629','#f4d595','#c28649','#ffdea5','#af7440');
      for(const [u,b,col] of [[20,4,'#1f1010'],[22,1.3,gold],[23.5,1,'#ffe5b788'],[27,.94,gold],[30,.5,gold]]) line(u,0,u,300,col,b);
      const z = (w-x-30)/145;
      c.save();c.translate(29,0);c.scale(z,1);
      light(62,106,108,174,'#cf693133','#c87e3100');
      for(let i=0;i<280;i++) {
        const xx = rnd()*150, yy = rnd()*300;
        spot(xx,yy,rnd()*1.39,.5+rnd()*.62,rnd()>.25?'#f8c98045':'#fad888ac');
      }
      c.save();
      c.translate(1,78);
      c.scale(.963*clamp(1/z,.84,1),.954*clamp(z,.783,1.05));
      c.translate(z>1?(z-.94)*35:-1,-75);
      swallow();
      c.restore();
      const twig = 'M155 291 Q121 253 115 232 C105 213 74 226 52 191 Q43 177 51 155 Q48 139 31 126 M115 230 Q99 198 111 157 M77 211 Q42 206 20 222 M50 157 Q56 140 81 131';
      stroke(twig,'#301414',6);
      stroke(twig,gold,4.4);
      stroke(twig,'#663920',2.4);
      stroke(twig,'#edc775',.74);
      for(const [f,g,j,a] of [[113,224,.89,.35],[95,214,.84,-.12],[56,194,.98,-1.02],[47,166,.8,-.73],[112,177,.85,.8],[61,149,.56,1.13],[66,207,.96,-2.41],[120,245,1.12,-2.19],[43,216,.63,-2.58]]) leaf(f,g,j,a);
      for(const [f,g,j,a] of [[107,166,.66,.18],[38,138,.57,.2],[55,185,1.15,.1],[88,208,.87,.52],[35,225,.57,-.4],[112,243,.68,.22],[75,136,.49,1.1]]) {
        c.save(); c.translate(f,g); c.scale(clamp(1/z,.875,1.095),clamp(z,.878,1.065));
        blossom(0,0,j,a); c.restore();
      }
      for (const [f,g,a] of [[39,110,.4],[117,129,1.8],[16,174,-.4],[62,248,1.34],[106,35,-.8],[100,275,-.18],[21,47,1.6],[44,30,-1.06]]) {
        c.save();c.translate(f,g);c.rotate(a);
        fill('M0 0Q-9 -8 -4 -11Q3 -12 0 0',grad(0,-13,0,0,'#ffe1c8','#d56146'));
        c.restore();
      }
      c.restore();
      c.restore();
    }

    function paint() {
      soundboard();
      const cap = w-min(.12*w+69, w*.249), shear = -.12*clamp(w/852, .62, 1);
      const rows = [];
      for (let i=-1; i<=5; i++) {
        const x = (.124 + .062*i)*w;
        const Y = 25.7+52.8*i, X = cap+(Y-150)*shear;
        const slope = (-38+i*5)/w;
        const y = Y + (x-X)*slope;
        const k = (.93+.026*i)*clamp(w/700,.74,1.07);
        const width = (2.75 - .159*i + (i===3 ? .28 : 0))*clamp(1/scale,.86,1.4);
        const hue = i===3;
        const left = y - x*(slope-.032);
        rows.push({x,y,X,Y,k,width,left,hue});
        for (const [offset, weight, color] of [[12,8,'#33130511'],[12,4.4,'#39120427'],[11,1.73,'#431c0a46']]) {
          line(0,left+offset,x+5,y+offset,color,weight);
          line(x+5,y+offset,X+3,Y+offset*.69,color,weight);
        }
      }
      lid(cap,shear);
      rows.forEach(({x,y,X,Y,k,width,left,hue},j) => {
        bridge(x,y,k);
        line(0,left,x,y,'#3a190ebb',width+.96);
        line(0,left,x,y,hue?'#39866a':'#c2ae91',width);
        line(0,left-.53,x,y-.53,hue?'#a4dfbc':'#f3dcaf',width*.38);
        spot(X+11,Y+4,4.6,4.6,'#bf875d');
        spot(X+11,Y+4,3.85,3.85,'#160e0d');
        line(X-1,Y,X+11,Y+4,hue?'#45966d':'#c6aa82',width);
        line(X-1,Y-.47,X+11,Y+3.4,hue?'#8ddeb3':'#ffefca',width*.4);
        if(j===0||j===6){
          line(x,y,X,Y,'#3b1c16b3',width+.6);
          line(x,y,X,Y,'#b79c7997',width);
        }else{
          const aim = w*(.557+.019*j)-clamp((875-w)/340)*.046*w;
          makeString(x,y,X,Y,width,(aim-x)/(X-x),hue);
        }
      });
      // Feather the macro crop into the transparent margins.
      c.save();
      c.globalCompositeOperation='destination-in';
      c.fillStyle = grad(0,0,w,0,'#0000',[.075,'#000'],[.967,'#000'],'#0000');
      c.fillRect(0,0,w,300);
      c.fillStyle = grad(0,0,0,300,'#0000',[.075,'#000'],[.93,'#000'],'#0000');
      c.fillRect(0,0,w,300);
      c.restore();
    }
    function sustain() {}
    function locate(x,y) {
      let best = 100, key = -1;
      for (let i=0; i<5; i++) {
        const s = strings[i];
        const d = abs(y - mix(s.y,s.Y,(x-s.x)/(s.X-s.x)));
        if (d < best) { best = d; key = i; }
      }
      if (key < 0) return -1;
      const s = strings[key];
      return best<=34 && x>=s.x-18 && x<=s.X+18 ? key : -1;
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
