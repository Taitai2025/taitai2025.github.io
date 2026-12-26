/* Golden paddies • a transverse flute on a cattle path. Coordinates refer to
   the painted ground rather than the screen, so reeds, birds and the herder
   keep their footing when the composition changes. */
(() => {
  'use strict';
  const key = 'harvest';
  const plate = ratio => ratio < 1.1 ? 'harvest-tall.webp' : 'harvest-wide.webp';
  (window.GuoyueScenes ||= {})[key] = ({ctx, asset}) => {
    const {sin,cos,min,max,exp,abs,sqrt,floor,PI} = Math, TAU=PI*2;
    let seed=14117785;
    const random=()=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)/4294967296);
    const r=(a,b)=>a+random()*(b-a), choose=list=>list[floor(random()*list.length)];
    const clamp=v=>min(1,max(0,v)), swell=v=>exp(-v*v), wrap=(v,s)=>v-s*floor(v/s);
    let p=ctx,w,h,mob,a,scale,W,L,U,img,hero,ratio,art,wind=0,blow=0;
    const H=1200,events=[],wings=[],plants=[],shafts=[],swallows=[],foliage=[];
    function ink(d,fill,c,pen=1){
      const z=new Path2D(d);
      if(fill){p.fillStyle=fill;p.fill(z)}
      if(c){p.strokeStyle=c;p.lineWidth=pen*.91;p.stroke(z)}
      return z
    }
    const line=(d,c,n=1)=>ink(d,null,c,n);
    function oval(x,y,rx,ry,c,angle=0){
      p.beginPath();p.ellipse(x,y,rx,ry,angle,0,TAU);p.fillStyle=c;p.fill();
    }
    function dye(x,y,X,Y,...colors){
      const g=p.createLinearGradient(x,y,X,Y);
      colors.forEach((c,i)=>g.addColorStop(i/(colors.length-1),c));
      return g
    }
    function stamp(x,y,b,h,m,fn){
      const c=document.createElement('canvas');
      c.width=Math.ceil(b*m);c.height=Math.ceil(h*m);p=c.getContext('2d');
      p.scale(m,m);p.translate(-x,-y);p.lineCap=p.lineJoin='round';fn();
      const sheet=p.getImageData(0,0,c.width,c.height),pixels=sheet.data;
      for(let i=0;i<pixels.length;i+=4){
        if(!pixels[i+3])continue;
        const jitter=8.4*(random()+random()+random()-1.5);
        pixels[i]+=jitter+3.1;pixels[i+1]+=jitter+2.1;pixels[i+2]+=jitter+.6;
      }
      p.putImageData(sheet,0,0);p=ctx;
      return Object.assign(()=>p.drawImage(c,x,y,b,h),{canvas:c})
    }
    // Pigment and broken brushwork stay local to the mounted figure.
    function pigment(path,x,y,b,h,num,colors,span=3){
      p.save();p.clip(path);
      for(let i=0;i<num;i++){
        const X=x+r(0,b),Y=y+r(0,h);
        p.globalAlpha=r(.031,.23);
        oval(X,Y,r(.18,span),r(.22,span*.4),choose(colors),r(-.8,.76))
      }
      p.restore()
    }
    const dark='#1c2221',light='#ffcf77';
    function ox(){
      const hind=dye(65,-96,82,-3,'#151919','#1e2422','#342824');
      // Back legs are in shade and a little ahead of the near pair.
      ink('M-69 -109 Q-70 -90 -59 -70 Q-57 -62 -54 -55 L-39 -24 Q-36 -19 -39 -14 L-43 -8 L-43 -4 L-19 -4 Q-17 -9 -24 -14 L-31 -19 L-35 -43 Q-37 -61 -34 -68 L-28 -100 Z',hind,dark,1.3);
      ink('M75 -128 Q69 -106 95 -86 Q108 -78 125 -65 Q127 -55 132 -47 L143 -19 L138 -13 L134 -6 Q140 -3 155 -4 L159 -8 L155 -19 Q140 -45 145 -66 Q147 -71 140 -82 Q132 -100 138 -131 Z',hind,dark,1.3);
      line('M137 -59 Q138 -42 147 -21 M-38 -64 Q-44 -58 -39 -41','#634d3a',1.6);
      const c=ink('M-96 -155 Q-76 -168 -66 -174 Q-59 -181 -43 -181 C-18 -181 -16 -174 7 -174 C36 -174 70 -178 92 -183 C100 -186 108 -186 115 -182 Q120 -179 130 -176 Q152 -168 150 -150 Q150 -136 140 -116 Q137 -108 131 -101 C121 -85 105 -86 94 -83 C61 -72 46 -59 3 -62 Q-23 -61 -44 -70 L-65 -77 Q-83 -77 -95 -86 C-102 -91 -102 -90 -116 -94 L-129 -114 L-121 -155 Z',
        dye(-3,-185,8,-61,'#7d654b','#524a3d','#373938','#292b2a','#1f2223'),dark,1.6);
      pigment(c,-139,-187,294,134,3970,['#c6a565','#ecdca2','#20272a','#090f12'],3.6);
      ink('M-19 -131 Q-5 -127 13 -137 C51 -151 64 -161 77 -161 Q51 -149 54 -132 C58 -116 75 -103 69 -99 Q45 -65 -10 -75 Q-43 -79 -57 -93 Q-42 -101 -38 -126 Z','#ac866126');
      line('M-31 -94 Q-9 -69 34 -84 M24 -107 Q37 -108 41 -119 M-26 -98 Q-18 -82 12 -83 M-11 -105 Q2 -97 20 -100','#b99d7244',1.27);
      // Shoulder, brisket and folds in the hide.
      ink('M-94 -152 Q-78 -165 -68 -171 Q-52 -180 -38 -168 C-70 -161 -38 -111 -56 -89 Q-72 -83 -95 -109 Q-103 -129 -94 -152Z','#81644e59');
      line('M-69 -168 Q-51 -169 -54 -147 M-49 -152 Q-43 -133 -46 -121 M-48 -102 Q-35 -89 -32 -76 M49 -153 Q72 -166 79 -165 M43 -115 Q56 -104 70 -105','#24211d72',1.48);
      // Near leg with split hoof.
      const leg=ink('M-83 -136 Q-99 -108 -85 -81 Q-77 -67 -79 -56 Q-79 -44 -90 -22 Q-98 -13 -98 -4 L-91 -2 L-77 -2 L-75 -7 L-75 -15 Q-70 -37 -63 -44 Q-59 -46 -59 -57 Q-60 -70 -54 -80 Q-46 -94 -49 -110 Q-51 -125 -55 -132 Z',dye(-86,-122,-56,-47,'#47443d','#303336','#262626','#403a30'));
      pigment(leg,-102,-136,56,145,821,['#baa071','#252624','#0c1717']);
      line('M-84 -116 Q-88 -102 -78 -81 Q-70 -65 -76 -52 M-48 -114 Q-44 -89 -61 -78 Q-66 -71 -64 -63 M-74 -52 Q-76 -34 -88 -19','#1f201e',1.7);
      line('M-82 -103 Q-78 -91 -69 -89 M-67 -75 Q-65 -82 -61 -84 M-68 -55 Q-62 -62 -67 -70 M-68 -44 Q-71 -29 -81 -20','#826b52',1.35);
      ink('M-98 -4 Q-98 -9 -93 -15 Q-85 -18 -76 -12 L-75 -4 Q-80 0 -98 -4Z','#19191b','#1c1b18',1.1);
      line('M-91 -3 L-90 -10 M-96 -8 L-91 -12 M-84 -15 L-77 -11 M-40 -9 L-38 -11 M-34 -10 L-34 -4 M137 -7 L145 -12 M144 -6 L145 -9','#8a7352',1.1);
      const rump=ink('M135 -163 C105 -182 75 -171 73 -148 Q72 -128 64 -119 Q59 -106 69 -94 L96 -67 L98 -56 Q99 -34 89 -18 L82 -14 L79 -3 Q88 1 106 -3 L106 -13 L109 -20 Q111 -42 117 -55 L123 -65 Q123 -70 117 -77 Q113 -91 125 -107 Q145 -130 138 -148 Z',dye(80,-177,113,-24,'#786149','#55503f','#35393a','#272725','#3d352c'));
      pigment(rump,61,-182,81,190,1941,['#dbc290','#c2a066','#8a6c50','#282321','#151716']);
      ink('M104 -117 Q95 -86 112 -70 Q106 -68 102 -69 Q85 -93 75 -90 Q89 -88 104 -117Z','#20232482');
      line('M68 -129 Q70 -140 78 -148 M73 -99 Q90 -78 96 -68 Q100 -63 98 -50 Q98 -33 88 -18 M115 -81 Q109 -91 123 -104 Q135 -118 134 -132','#222421',1.81);
      line('M101 -72 Q112 -55 117 -67 M108 -54 Q104 -24 97 -20 M113 -86 Q97 -97 106 -112 M78 -150 Q88 -166 106 -165 M98 -96 Q90 -134 126 -157','#bc955f8b',1.52);
      ink('M80 -4 L83 -14 L98 -17 Q109 -14 106 -3 Q96 2 80 -4Z','#201e1d','#171816',1.16);
      line('M89 -3 L93 -10 M84 -12 L92 -15 M99 -15 L105 -13','#91744e',1.16);
      // Backlight on the spine and rump.
      line('M-112 -152 Q-86 -157 -66 -173 Q-56 -183 -34 -179 M12 -174 Q48 -173 91 -183 Q105 -187 113 -182 L131 -176 Q148 -170 149 -155',light,1.93);
      line('M109 -177 Q140 -173 144 -155 M126 -170 Q137 -167 142 -156 M138 -124 Q135 -115 126 -105 M114 -81 L120 -67 M111 -42 L106 -23','#bd8e50',1.33);
      // A folded indigo cloth, bound by braided straw.
      ink('M-48 -175 Q-10 -181 18 -178 L52 -177 L65 -137 C53 -129 17 -127 -25 -133 Z','#2e3024',dark,1.18);
      ink('M-41 -174 Q-6 -182 50 -177 L58 -144 Q38 -135 -26 -138 Z',dye(4,-177,20,-138,'#233532','#65442b','#935d33'),dark,1.35);
      line('M-32 -142 Q22 -140 55 -146 M47 -176 L53 -145','#caa363',1.62);
      for(let i=0;i<32;i++){
        const x=-31+i*2.64;line('M'+x+' -174 l'+r(6,11)+' '+r(26,37),'#dca45395',r(.38,.91))
      }
      line('M44 -173 Q53 -112 37 -68 M49 -174 Q58 -113 42 -69','#29241d',3.73);
      line('M43 -173 Q52 -112 36 -68 M48 -174 Q57 -113 41 -69','#a47a43',1.42)
    }
    function oxHead(){
      // Crescent far horn, neck and relaxed muzzle turn about the shoulder.
      ink('M-148 -143 C-167 -152 -174 -171 -168 -199 C-183 -180 -186 -144 -157 -126Z',dye(-185,-171,-153,-149,'#c39659','#564331','#252626'),dark,1.5);
      line('M-169 -196 C-175 -164 -161 -154 -153 -148',light,1.54);
      const neck=ink('M-79 -163 Q-111 -165 -143 -148 L-157 -127 L-145 -90 Q-122 -92 -110 -82 Q-99 -76 -93 -86 Q-79 -100 -72 -129 Z',dye(-114,-160,-93,-88,'#504535','#403c34','#2c2d2c','#242421'));
      pigment(neck,-147,-161,81,78,880,['#ebcd87','#242a26','#121414']);
      line('M-79 -164 Q-111 -164 -137 -151','#29231d',1.7);
      line('M-85 -164 Q-108 -165 -133 -154 M-102 -162 L-115 -158',light,1.38);
      line('M-113 -144 Q-125 -112 -98 -86 M-109 -127 Q-108 -100 -95 -98 M-111 -118 Q-105 -97 -99 -96 M-144 -97 Q-127 -98 -112 -86','#1f2020',1.31);
      ink('M-89 -164 C-105 -145 -119 -103 -94 -83 L-101 -79 C-132 -101 -113 -150 -96 -164Z','#753521','#251d1b',1.41);
      line('M-95 -163 Q-124 -113 -100 -85','#e8af51',1.93);
      ink('M-102 -85 L-96 -86 L-96 -75 L-102 -72Z','#31271f');
      ink('M-109 -63 Q-108 -75 -100 -76 Q-92 -73 -91 -62 Q-100 -58 -109 -63Z',dye(-108,-70,-94,-68,'#955c26','#ffcb5a','#9f6028'),dark,1.24);
      oval(-100,-62,9,2.46,'#34251d');oval(-101,-59,1.94,2.87,'#523623');
      ink('M-161 -133 Q-172 -147 -190 -137 Q-186 -125 -169 -125Z','#473d33',dark,1.26);
      const hd=ink('M-121 -143 C-135 -156 -150 -151 -161 -139 Q-174 -132 -176 -118 Q-180 -102 -193 -91 C-206 -88 -211 -78 -202 -66 Q-197 -59 -180 -62 Q-174 -62 -168 -69 C-156 -78 -139 -78 -128 -94 Q-116 -111 -121 -143 Z',dye(-169,-142,-143,-87,'#6f5740','#4b453c','#353835','#242624'),dark,1.53);
      pigment(hd,-201,-152,85,102,1101,['#efbd73','#27241e','#091313']);
      ink('M-162 -132 Q-170 -125 -173 -111 C-179 -101 -187 -91 -192 -87 L-182 -85 Q-168 -102 -163 -103 Q-147 -119 -162 -132Z','#c7945a44');
      line('M-160 -135 Q-170 -125 -173 -115 Q-183 -99 -191 -91 M-142 -110 Q-135 -103 -143 -92 Q-146 -87 -158 -82','#b28a5e',1.26);
      ink('M-207 -80 Q-196 -96 -179 -85 Q-164 -80 -171 -68 Q-178 -60 -196 -63 Q-207 -67 -207 -80Z',dye(-198,-87,-187,-62,'#675143','#523e33','#312923'),dark,1.5);
      oval(-194,-81,5.1,2.2,'#1c1918',-.31);oval(-179,-77,4.9,2.52,'#181817',-.17);
      line('M-200 -80 Q-197 -86 -192 -84 M-185 -76 Q-181 -81 -176 -79 M-200 -70 Q-188 -66 -178 -69','#b6885b',.98);
      line('M-203 -70 Q-191 -66 -177 -70 M-146 -96 Q-156 -96 -170 -82','#1c1c1c',1.38);
      // Closed outer eyelid, glint and horn ridges.
      ink('M-164 -114 Q-157 -121 -147 -116 L-151 -111 Q-158 -106 -164 -114Z','#141816','#81644a',1.03);
      oval(-158,-115,1.42,1.13,'#ffe7b2');line('M-166 -117 Q-158 -124 -146 -120','#c1955b',1.03);
      const horn=ink('M-149 -140 Q-150 -130 -144 -124 C-114 -120 -78 -149 -71 -208 C-88 -177 -100 -155 -137 -145 Z',dye(-124,-161,-108,-137,'#d0a865','#876440','#40322c','#2c2922'),dark,1.82);
      pigment(horn,-143,-205,72,86,839,['#fcdd9b','#342924','#a27649']);
      for(let j=0;j<8;j++)line('M'+(-142+j*4.5)+' '+(-143-j*.79-j*j*.12)+' q-1 8 7 13','#34282486',1.18);
      line('M-146 -141 C-104 -149 -88 -176 -72 -205','#ffd277',1.52);
      line('M-144 -138 Q-122 -141 -113 -150 M-128 -130 Q-113 -134 -94 -157','#dab16d',1.13);
      // Halter.
      line('M-193 -88 Q-178 -90 -170 -74 M-174 -82 Q-149 -83 -137 -118','#33251b',3.89);
      line('M-193 -88 Q-178 -90 -170 -74 M-174 -82 Q-149 -83 -137 -118','#dbab64',1.51);
      oval(-174,-81,3.87,3.45,'#a5733e');oval(-175,-82,1.72,1.47,light);
    }
    function ear(){
      ink('M-140 -120 Q-132 -129 -119 -123 Q-109 -119 -99 -122 Q-111 -105 -129 -108 L-139 -114Z','#352c26',dark,1.52);
      ink('M-136 -118 Q-127 -122 -108 -119 Q-126 -106 -136 -118Z','#957052');
      line('M-137 -123 Q-129 -126 -118 -122 Q-111 -120 -103 -121','#dca562',1.24)
    }

    function herder(){
      const face=dye(-36,-252,-1,-248,'#db8445','#f0b463','#9b522f'),jade=dye(-16,-235,28,-203,'#42706a','#376461','#234a4c','#132e35');
      // Bare heel rests on the shoulder. A blue sash ties the gathered trousers.
      ink('M-72 -152 Q-83 -132 -90 -120 L-96 -117 L-109 -119 Q-115 -118 -110 -113 Q-106 -109 -94 -105 L-83 -102 Q-78 -102 -78 -111 L-73 -120 L-55 -142 Z',face,dark,1.3);
      line('M-108 -115 L-103 -112 M-92 -111 L-84 -108 M-88 -121 L-78 -138','#fbd596',1.01);
      const robe=ink('M12 -195 Q11 -185 29 -180 Q39 -166 15 -160 Q-8 -155 -45 -168 Q-50 -156 -60 -135 Q-74 -137 -84 -148 Q-76 -175 -67 -188 Q-62 -193 -50 -190 Q-22 -192 -8 -198Z',dye(0,-188,-3,-135,'#354752','#263b45','#1f2c37','#2b3f47'),dark,1.62);
      pigment(robe,-83,-194,120,65,810,['#18363b','#d2bc89','#172629']);
      ink('M-83 -152 Q-74 -141 -59 -140 L-56 -133 Q-68 -130 -85 -143Z','#5c7468',dark,1.4);
      line('M-83 -149 Q-77 -141 -59 -136 M-70 -164 Q-63 -173 -59 -176 M-66 -174 Q-60 -183 -46 -184 M-49 -181 Q-39 -176 -35 -176 M-18 -168 L-9 -166','#c3ae79',1.12);
      line('M-57 -166 Q-42 -180 -32 -171 M-69 -158 L-56 -173 M-52 -180 L-30 -170 M-39 -182 Q-14 -182 -4 -172','#142a34',2.17);
      // Far sleeve and forearm.
      ink('M-23 -236 Q-40 -232 -61 -217 L-77 -215 Q-76 -202 -62 -198 Q-52 -195 -31 -204 Q-18 -212 -9 -224Z','#254847',dark,1.4);
      ink('M-61 -218 L-67 -231 Q-66 -235 -70 -239 Q-72 -244 -76 -243 L-84 -240 L-82 -225 Q-82 -215 -74 -211Z',face,dark,1.29);
      ink('M-79 -219 L-63 -222 L-55 -205 L-63 -201 Q-79 -203 -79 -219Z','#81a18a',dark,1.3);
      // Shirt, waist knot and crossover lapels.
      const shirt=ink('M-22 -238 Q-31 -227 -30 -216 Q-29 -204 -32 -195 L-39 -184 Q-22 -183 -12 -178 Q13 -173 38 -181 C32 -189 29 -204 27 -216 Q23 -239 -7 -244Z',jade,dark,1.49);
      pigment(shirt,-41,-246,80,76,1024,['#e4d49f','#183532','#618884']);
      line('M-29 -226 Q-18 -217 -15 -204 M-22 -232 Q-5 -219 -6 -203 M-21 -232 L-9 -222 M29 -203 L33 -187','#779282',1.84);
      line('M-17 -212 L-12 -199 M-7 -193 L22 -205 M16 -206 L22 -222 M-25 -182 Q-5 -179 6 -180','#162f36',1.73);
      ink('M-31 -198 Q1 -193 31 -200 L32 -191 Q9 -184 -35 -188Z','#973628',dark,1.29);
      line('M-32 -196 Q-13 -192 29 -198 M-12 -190 L-5 -190','#e8994d',1.37);
      ink('M10 -197 L17 -201 L21 -193 L17 -187 L30 -166 L24 -165 L13 -185 L12 -159 L6 -160 L9 -189Z','#ac4430',dark,1.14);
      // Face in profile, topknot and red neckerchief.
      ink('M-24 -254 L-21 -237 Q-18 -228 -12 -229 L2 -240 L-3 -260Z','#be6d3d',dark,1.08);
      ink('M-32 -272 C-43 -265 -36 -260 -41 -255 Q-45 -251 -39 -250 L-38 -245 Q-35 -236 -26 -237 Q-17 -237 -12 -243 C-2 -241 3 -253 1 -262 Q-1 -278 -18 -276Z',face,dark,1.28);
      ink('M-36 -267 C-27 -267 -22 -264 -22 -256 Q-18 -251 -14 -251 L-16 -259 Q-6 -253 -8 -247 C-1 -246 11 -254 8 -269 Q8 -287 -7 -287 Q-13 -296 -22 -289 Q-31 -285 -30 -278 L-42 -274 Z','#202625',dark,1.3);
      ink('M-15 -252 C-11 -259 -5 -253 -10 -249 Q-14 -245 -15 -249Z','#e5a35c','#6a4128',.92);
      line('M-34 -258 Q-31 -261 -27 -258 M-36 -254 Q-34 -252 -30 -254 M-39 -246 L-34 -246 M-37 -244 L-35 -244','#4c2c20',1.3);
      oval(-27,-249,4.7,2.2,'#ca613754');
      ink('M-22 -237 Q-6 -240 0 -248 Q10 -247 10 -238 L2 -236 L-10 -224 Q-20 -228 -22 -237Z','#b53825',dark,1.34);
      line('M-19 -237 Q-7 -237 0 -246 M-12 -227 L-1 -235','#ff9561',1.62);
      // Woven hat. Uneven ribs are incised into the ochre rim.
      const hat=ink('M-68 -268 Q-43 -288 -23 -301 L-17 -304 Q-13 -306 -9 -305 Q16 -293 42 -282 Q32 -274 9 -271 Q-23 -264 -57 -265Z',dye(-51,-274,15,-284,'#a46a30','#c58c37','#dfaa47','#f6c556'),dark,1.34);
      pigment(hat,-64,-305,110,41,1005,['#503f24','#fbe2a2','#7a4418']);
      p.save();p.clip(hat);
      for(let i=0;i<29;i++){
        let x=-67+i*3.9,y=-262-(x+61)*.14;
        line('M-13 -305 L'+x+' '+y,i%3?'#6d461f89':'#ffefa172',r(.42,.97))
      }
      p.restore();
      line('M-66 -269 Q-21 -267 41 -283 M-40 -285 Q-21 -282 13 -296','#674323',1.75);
      line('M-66 -270 Q-26 -269 40 -284 M-19 -303 Q-14 -306 -9 -304 L42 -282','#ffe498',1.4);
      line('M-51 -264 Q-41 -227 -18 -233 Q-7 -237 7 -270','#543321',1.04);
      // Transverse bamboo flute and its knotted silk end.
      line('M-130 -224 L-16 -250','#382b21',6.12);
      line('M-129 -225 L-18 -250','#b67c32',3.61);
      line('M-126 -226 L-17 -251','#ffdf91',1.02);
      for(const x of [-129,-125,-113,-98,-71,-42,-23,-20]){
        const y=-224-(x+130)*.229;
        line('M'+x+' '+(y-2.87)+' l1.22 5.22','#392f21',1.73)
      }
      ink('M-85 -232 Q-85 -238 -81 -238 L-78 -236 Q-79 -242 -75 -241 L-72 -238 L-69 -239 Q-66 -237 -69 -232 L-75 -226 L-81 -229Z','#e6a065','#482e21',1.12);
      line('M-78 -235 L-77 -232 M-82 -236 L-80 -231 M-73 -238 L-72 -234','#995529',1.04);
      // Forward sleeve crosses the torso.
      ink('M-36 -221 Q-43 -226 -46 -239 Q-48 -246 -52 -243 L-52 -239 L-56 -243 Q-60 -242 -60 -239 L-57 -230 Q-55 -223 -48 -214Z',face,dark,1.36);
      line('M-52 -240 L-50 -235 M-57 -239 L-54 -234 M-55 -233 L-49 -218','#985832',1.15);
      const sleeve=ink('M-46 -222 C-29 -220 -11 -240 3 -236 Q16 -231 10 -221 Q-12 -199 -33 -202 L-46 -210 Q-49 -212 -46 -222Z',dye(-29,-234,-22,-200,'#528074','#416962','#30535a','#1f3943'),dark,1.4);
      pigment(sleeve,-48,-235,63,37,430,['#b9bf88','#141e26','#6c7063']);
      ink('M-50 -226 Q-43 -222 -37 -225 L-32 -212 L-38 -203 Q-49 -202 -53 -220Z','#9ab09a',dark,1.19);
      line('M-46 -224 L-40 -209 M-28 -221 Q-24 -221 -19 -225 M-25 -213 Q-11 -215 -6 -220 M4 -234 Q12 -232 11 -225','#c5ca9b',1.21);
      line('M-23 -209 Q-7 -211 4 -226 M-10 -224 L-3 -228 M15 -210 L13 -221','#1d3840',1.33);
      line('M10 -238 Q23 -236 26 -217 M29 -197 L34 -184',light,1.61)
    }
    function paintFigure(){
      const k=max(1.8,min(3,ratio*scale*1.35));
      return {
        body:stamp(-142,-201,315,214,k,ox),
        head:stamp(-219,-217,167,177,k,oxHead),
        ear:stamp(-144,-139,53,38,k,ear),
        player:stamp(-140,-312,193,225,k,herder)
      }
    }
    function buffalo(t,pulse,still){
      p.save();p.translate(9,749);p.scale(hero,hero);
      for(const x of [-87,-31,92,149]){
        oval(x-8,-2,33,3.3,'#301e0e33');oval(x-1,-3,17,2.9,'#291b0f88')
      }
      const breathe=sin(t*1.62)*.0047,sway=sin(t*1.46+.42)*.017;
      const nod=sin(t*.967+.7)*.056+cos(t*1.93)*.029+.029-.13*pulse;
      p.scale(1,1+breathe);
      const flick=sin(t*1.31)*.27+sin(t*3.36)*.11+.91*(max(0,sin(t*.89+1.8))**5)+.38*pulse;
      p.save();p.translate(144,-165);p.rotate(-flick*.61);
      line('M0 0 Q13 24 10 47 Q5 75 13 98','#26201c',5.73);
      line('M2 1 Q14 24 11 47 Q6 74 14 92','#956544',1.3);
      p.translate(13,93);p.rotate(-.16+sin(t*1.85+.72)*.32-flick*.42);
      ink('M-1 -5 Q-13 13 2 34 L-1 20 L8 28 L4 18 Q9 23 11 24 Q6 15 4 4Z','#26231f','#292019',1.03);p.restore();
      art.body();
      p.save();p.translate(-81,-146);p.rotate(nod);p.translate(81,146);art.head();
      const twitch=still?0:max(0,sin(t*3.01+.61))**14;
      p.translate(-136,-119);p.rotate(.13*sin(t*1.21)-.37*twitch);p.translate(136,119);art.ear();p.restore();
      const x=-81-93*cos(nod)-65*sin(nod), y=-146-93*sin(nod)+65*cos(nod);
      const loop='M'+x+' '+y+' Q-116 '+(-16+9*sin(2*t))+' -72 -94 Q-39 -136 -30 -188';
      line(loop,'#433120',3.5);line(loop,'#d39948',1.48);
      p.save();p.translate(2,-177);p.rotate(sway-.014*pulse);p.translate(-2,177);
      // The free ends of the red neckerchief lift in the same wind as the rice.
      const crest=6*sin(t*3.28)+17*blow,z=5*cos(t*2.46)+12*wind;
      ink('M-5 -244 C26 '+(-249-crest)+' 48 '+(-215-crest)+' 83 '+(-226-z)+' Q71 '+(-219-z)+' 72 '+(-220-z)+' L81 '+(-217-z)+' C44 '+(-206-crest)+' 25 '+(-240-crest)+' 0 -232Z','#bf4128','#682920',1.1);
      line('M1 -243 C26 '+(-247-crest)+' 49 '+(-213-crest)+' 81 '+(-226-z),'#ff8640',1.36);
      ink('M0 -239 Q22 '+(-230-crest)+' 28 -218 Q42 '+(-202-z)+' 52 '+(-205-z)+' Q30 '+(-191-z)+' 14 -223Z','#9e3525');
      art.player();
      p.translate(-122,-226);p.rotate(-.38-.25*sin(t*2.23)-wind*.61);
      line('M0 0 L0 13','#62291b',1.32);oval(0,14,2.81,2.57,'#bb4223');
      ink('M0 16 Q-5 18 -4 32 L-2 29 L-1 31 L2 29 L4 32 Q6 19 0 16Z','#c3361a','#8f3520',.94);
      line('M-1 17 L-3 29','#f68032',1.21);
      p.restore();p.restore()
    }


    function egret(x,y,size,angle,phase,direction,fly=1){
      // The elbow leads the outer feathers through each stroke.
      const elbow=sin(phase),fingers=sin(phase-.83);
      p.save();p.translate(x,y);p.scale(size*direction,size);p.rotate(angle);
      const beak='#ab6624',outline='#635833',wing='#fffae0';
      function halfWing(far){
        p.save();
        const bend=elbow*(far?.78:1),outer=fingers*(far?.86:1);
        const y=-17*bend-(far?2:0),u=y-19*outer,a=far?11:-8,b=a+(far?3:-13);
        p.beginPath();p.moveTo(4,1);
        p.quadraticCurveTo((4+a)*.5+4,y*.64,a+4,y);
        p.quadraticCurveTo(b+7,u+outer*6,b+3,u);
        for(let j=0;j<5;j++)p.quadraticCurveTo(b-j*2.3+1,u+j*.68+outer*3,b-j*2.3-2,u+j*.68+outer);
        p.quadraticCurveTo(a-8,y*.81-1,-7,2);
        p.closePath();p.fillStyle=far?'#d2ccaf':wing;p.fill();p.strokeStyle='#847044af';p.lineWidth=.67;p.stroke();
        if(!far){
          p.beginPath();
          for(let j=1;j<5;j++){
            p.moveTo(a+1-j*.84,y*.91);
            p.lineTo(b+2-j*2.31,u+j*.68+outer*2)
          }
          p.strokeStyle='#cfc6a4';p.lineWidth=.69;p.stroke()
        }
        p.restore()
      }
      if(fly>.1)halfWing(true);
      const feet=1-fly;
      line('M-7 1 l'+(-20*fly-2)+' '+(17*feet+1.9)+' m-1 1 l'+(3-5*fly)+' 0 M-3 2 l'+(-19*fly+1.2)+' '+(19*feet+1.3),'#53482a',1.18);
      ink('M-14 2 Q-5 -6 5 -3 Q11 -2 9 2 Q6 6 -4 4 L-15 4Z',wing,outline,.62);
      const b=fly*7;
      const neck='M5 2 C18 1 '+(3+b)+' '+(-15+b)+' '+(13+b*.5)+' '+(-18+b);
      line(neck,outline,4.16);line(neck,'#fff8da',3.24);
      const hx=14+b*.5,hy=-18+b;
      oval(hx,hy,4.4,2.91,wing);oval(hx+1,hy-.51,.78,.78,outline);
      ink('M'+(hx+3)+' '+(hy-1)+' l10 1 l-10 1 Z',beak);
      if(fly>.1)halfWing(false);
      else ink('M3 -3 Q-1 -7 -14 1 Q0 4 3 -3Z','#f5f1d6','#cab993',.67);
      p.restore()
    }
    function birds(t,strength){
      const radius=U-L,arm=mob?.72:1,x0=mob?88:101;
      for(const z of swallows){
        const u=t*29+z.x+x0,angle=.24*sin(t*.64+z.z);
        const x=L-81+wrap(u-L+81,radius+162);
        const y=(mob?257:216)+z.y+18*sin(t*.52+z.z)+.045*(x0-x)+11*cos(x*.013+z.z*.27);
        p.save();p.translate(x,y);p.rotate(angle);p.scale(z.k*arm,z.k*arm);
        const a=-2.3-(1.4+5.6*max(0,cos(t*1.36+z.z)))*sin(t*9.72+z.z);
        ink('M-18 '+(a+1)+' Q-10 '+(a-4)+' 0 -1 Q9 '+(a-5.4)+' 15 '+(a-3)+' Q6 '+(a-2.6)+' 0 2.9 Q-8 '+(a-1.8)+' -18 '+(a+1)+'Z','#263e37');
        ink('M-2 0 L3 -2 L2 0 L5 1 L1 1 L-3 4 L-2 2 L-6 3Z','#203839');
        p.restore()
      }
      const x=mob?-191:-373, y=mob?700:708;
      egret(x,y,.86,.08*sin(t*.69),0,1,0);
      if(!mob)egret(x-59,y+5,.63,.17+.08*sin(t*.91+.71),0,-1,0)
    }
    function flutter(t){
      for(let i=wings.length-1;i>=0;i--){
        const bird=wings[i],age=t-bird.at;
        if(age<0)continue;
        if(age>6.6){wings.splice(i,1);continue}
        const d=bird.d,x=bird.x+d*bird.speed*(age+.45*age*age/(1+age));
        const lift=bird.v*(1-exp(-age*.79)),chase=age*17;
        const y=bird.y-lift-chase-6*sin(age*4.2+bird.r);
        const flap=age*9+bird.r+2*sin(age*1.6);
        p.globalAlpha=clamp(age*6+.1)*clamp((6.2-age)*1.2);
        egret(x,y,bird.k*(1-age*.078),-.44*exp(-age*1.31)+.079*sin(age*2.1),flap,d);
        p.globalAlpha=1
      }
    }
    function prepareAir(){
      for(let i=0;i<8;i++){
        swallows.push({x:-i*(mob?25:44)+r(-14,16),y:r(-23,18)+abs(3-i)*4,z:i*1.24,k:r(.49,.97)})
      }
      for(let i=0;i<(mob?21:39);i++){
        foliage.push({p:r(0,1),f:r(.73,1.23),x:r(-88,287),a:r(-8,8),z:r(1.8,6.5),
          c:choose(['#d97a2b','#a34726','#efb53d','#cd5320','#9c5821'])})
      }
      for(let i=0;i<(mob?678:1438);i++){
        const y=r(mob?510:475,734),x=r(L,U);
        if(mob?x< -87&&y<570:x< -380&&y<553)continue;
        shafts.push({x,y,l:r(1.7,5.7),ph:r(0,TAU),h:r(.6,1.1)})
      }
    }
    function air(t){
      p.globalAlpha=.061+.042*sin(t*.46)+blow*.077;
      p.save();p.translate(mob?118:205,mob?272:202);p.scale(mob?2.9:4.52,mob?2.6:3.8);art.sun();p.restore();p.globalAlpha=1;
      // Chimney smoke carries visibly into the foothills.
      const k=mob?.382:.96;
      p.save();p.translate(mob?-149:-592,mob?514:477);p.scale(k,k);
      for(let i=0;i<31;i++){
        const phase=wrap(i/31+t*.084,1),x=phase*(33+54*wind)+sin(phase*10-t*.73)*15*phase;
        p.save();p.translate(x,-phase*128);p.scale(.083+.44*phase,.091+.16*phase);
        p.globalAlpha=.23*(1-phase);art.smoke();p.restore()
      }
      p.restore();
      for(const f of foliage){
        const phase=wrap(f.p+t*.066*f.f,1),z=phase*phase;
        const x0=(mob?296:696)-f.x*(mob?.57:1);
        const x=x0-phase*(mob?190:342)+sin(phase*10+f.a)*54+35*wind;
        const y=(mob?331:213)+phase*(mob?460:563)+29*cos(phase*14+f.a);
        const turn=t*1.64+f.a,sz=f.z*(mob?.65:1);
        p.globalAlpha=clamp(phase*8)*clamp((1-z)*1.7)*.83;
        oval(x,y,sz,sz*(.15+.4*abs(cos(turn))),f.c,.87*sin(turn)+f.a)
      }
      p.globalAlpha=1;
      const waves=[];
      for(const e of events)waves.push({x:e.x+(t-e.at)*257,y:e.y,k:e.k*clamp(1-(t-e.at)/2)});
      p.fillStyle='#fff5ad';
      for(const m of shafts){
        let v=.21+.19*sin(t*2.5+m.x*.013+m.y*.048)+.24*cos(t*1.7+m.x*.03-m.y*.08+m.ph);
        for(const e of waves){
          if(abs(m.x-e.x)<249)v+=e.k*swell((m.x-e.x)/154)*.94;
        }
        m.tint=v<.21?0:min(4,Math.floor(v*5))
      }
      for(let j=1;j<=4;j++){
        p.beginPath();p.globalAlpha=.08+j*.19;
        for(const m of shafts)if(m.tint===j)p.rect(m.x+1.5*sin(t*3+m.ph),m.y,m.l,m.h);
        p.fill()
      }
      p.globalAlpha=1
    }
    function halo(size,color){
      return stamp(-size,-size,size*2,size*2,1,()=>{
        const paint=p.createRadialGradient(0,0,1,0,0,size);
        paint.addColorStop(0,color+'fe');paint.addColorStop(.46,color+'69');paint.addColorStop(1,color+'00');
        p.fillStyle=paint;p.fillRect(-size,-size,size*2,size*2)
      })
    }
    function ears(){
      const patterns=[['#7e5123','#e9a527','#ffdc65'],['#9e6723','#e5b43b','#ffe987'],['#5f5024','#d68820','#ffc75c'],['#614521','#c77322','#f6ba32']];
      const heads=patterns.map(([base,lit,gold],i)=>stamp(-6,-9,34,33,1.5,()=>{
        line('M0 7 Q-1 -6 10 -3 Q19 -2 21 14',base,1.3);
        for(let j=0;j<9;j++){
          const t=j/9,x=21*t,y=3+t*10-12*sin(t*PI);
          for(let k=0;k<3;k++){
            oval(x+r(-.62,.61),y+k*1.35,1.51,3,choose([base,lit,lit,gold]),-.71+.87*t+k*.22)
          }
        }
      }).canvas);
      // A single brushprint contains a handful of individually drawn stems.
      // Each bends about the roots. The canopy remains active even in WebKit
      // without issuing a separate textured draw call for every grain.
      const clumps=[[],[],[],[]];
      for(let k=0;k<4;k++){
        const height=[24,41,73,8][k],half=[35,41,67,33][k];
        const top=-1.57*height-7;
        for(let n=0;n<(k===3?3:9);n++){
          const brush=stamp(-half,top,2*half,-top+height*.56+1,1.22,()=>{
            const count=k===3?9:[12,10,11][k];
            for(let i=0;i<count;i++){
              const x=r(-20,20),y=r(-height*.41,height*.42),high=height*r(.58,1.26),lean=r(-.32,.42);
              const u=high*.0144,X=x+high*lean,Y=y-high;
              p.lineWidth=k===2?1.51:.96;p.strokeStyle=k===2?'#745621aa':k===0?'#7c69299c':'#806026ab';
              p.beginPath();p.moveTo(x,y);p.quadraticCurveTo(x+high*lean*.21,y-high*.52,X,Y+1.24);p.stroke();
              p.save();p.translate(X,Y);p.scale(lean<0?-u:u,u);
              p.drawImage(heads[k===0?floor(r(0,2)):floor(r(0,4))],-6,-9,34,33);p.restore()
            }
          });
          clumps[k].push(brush)
        }
      }
      return clumps
    }
    function furrows(){
      plants.length=0;
      for(let k=0;k<4;k++){
        const length=(k===3?390*hero:U-L+58),count=Math.ceil(length/38);
        const kind=art.rice[k];
        for(let i=0;i<count;i++){
          const x=(k===3?-196*hero:L-29)+length*(i+.5)/count+r(-6,6);
          const y=k===3?r(753,759):[818,934,1082][k]+[12,28,51][k]*sin(x*.0066+2.31*k)+11*cos(x*.017)+r(-17,18);
          plants.push({x,y,k,phase:r(0,TAU),scale:r(.87,1.14),tilt:r(-.072,.12),stamp:choose(kind),n:((i%5)+k)%5})
        }
      }
    }
    function reeds(t,pointer,notes){
      const pt=pointer.active?L+pointer.x*(U-L):-1e5;
      let layer=-2;
      for(const plant of plants){
        const {x,y,phase,k}=plant;
        if(k!==layer){layer=k;p.globalAlpha=k===2?.88:k===1?.74:.68}
        const soft=.16*sin(x*.011-t*2.84-y*.02)+.074*sin(phase+t*3.6);
        let lean=plant.tilt+soft+.39*wind+notes[plant.n]*.14;
        if(pointer.active&&abs(x-pt)<224)lean+=.48*swell((x-pt)/103);
        for(const pulse of events){
          const age=t-pulse.at,dx=x-pulse.x-age*322;
          if(abs(dx)<227)lean+=.68*pulse.k*swell(dx/106)*clamp(1-age*.51)
        }
        lean=Math.min(1.18,lean);
        p.save();p.transform(1,0,-lean,plant.scale*(1-.238*lean*lean),x,y);plant.stamp();p.restore()
      }
      p.globalAlpha=1
    }
    function resize(width,height,dpr){
      w=width;h=height;ratio=dpr||1;mob=w/h<1.1;a=mob?.53:.6;W=mob?1360:2760;
      scale=max(w/W,h/H);L=-w*a/scale;U=L+w/scale;
      img=asset(plate(w/h));hero=mob?.76:1;
      seed=14117785;swallows.length=foliage.length=shafts.length=0;events.length=wings.length=0;
      art=paintFigure();art.rice=ears();art.smoke=halo(66,'#fff4de');art.sun=halo(72,'#ffffda');
      prepareAir();furrows()
    }
    function press({x,y,index,velocity,time}){
      const X=L+x*(U-L),Y=H*.5+(y-.5)*h/scale,k=.51+.49*velocity;
      if(events.length>0&&time-events[events.length-1].at<.087)return;
      events.push({x:X,y:Y,at:time,k});
      if(events.length>5)events.shift();
      if(wings.length<6){
        const group=wings.length<2&&velocity>.68?2:1;
        for(let j=0;j<group;j++)wings.push({x:X+j*r(-47,34),y:Y+j*r(-12,21),at:time+j*.143,d:x>.52?-1:1,
          speed:r(89,121)*(mob?.71:1),r:r(.42,1.6),v:r(139,187)+index*14,k:(j?.71:1.23)*(mob?.79:1)})
      }
    }
    function draw({time,dt,still,energy,notes,pointer}){
      p.translate(a*w,h*.5);p.scale(scale,scale);p.translate(0,-H*.5);
      p.drawImage(img,-W*a,0,W,H);p.lineJoin=p.lineCap='round';
      let t=still?0:time;
      if(still){wind=blow=0;events.length=wings.length=0}
      else{
        while(events.length&&t-events[0].at>2.6)events.shift();
        const hit=events.length?events[events.length-1]:null;
        blow+=(max(energy*.77,hit?hit.k*exp(-2.28*max(0,t-hit.at)):0)-blow)*(1-exp(-9.2*dt));
        wind=.18+.16*sin(.83*t)+.083*cos(t*1.37)+.46*blow
      }
      air(t);birds(t,blow);buffalo(t,blow,still);
      reeds(t,still?{active:false}:pointer,still?[0,0,0,0,0]:notes);flutter(t)
    }
    function destroy(){events.length=wings.length=plants.length=shafts.length=swallows.length=foliage.length=0;art=null;img=null}
    return {resize,draw,press,destroy}
  };
  window.GuoyueScenes[key].assets=ratio=>[plate(ratio)]
})();
