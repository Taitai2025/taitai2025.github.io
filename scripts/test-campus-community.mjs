// Real generated pages; all interaction tests are offline and block networking.
import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
import test from 'node:test';
import {JSDOM} from 'jsdom';
const root=path.resolve(path.dirname(fileURLToPath(import.meta.url)),'..');
const origin='https://taitai2025.github.io';
const discussion='https://github.com/Taitai2025/taitai2025.github.io/discussions';
const routes=['/scores/','/scores/en/','/scores/community/','/scores/community/share/','/scores/community/participate/'];
const source=fs.readFileSync(path.join(root,'scores/community/community.js'),'utf8');
function page(route){return new JSDOM(fs.readFileSync(path.join(root,route,'index.html'),'utf8'),{url:origin+route,runScripts:'outside-only'});}
test('community front door retains working search, catalogue, planner and actual discussions',()=>{
  const dom=page('/scores/');try{
    const d=dom.window.document;
    assert.equal(d.querySelector('h1').textContent,'国乐同台');
    assert.match(d.querySelector('.campus-platform').textContent,/全球高校民族乐团共建/);
    assert.ok(d.querySelector('a[href="/scores/orchestras/submit/"]'));
    assert.ok(d.querySelector('a[href="/scores/en/"][hreflang=en]'));
    const form=d.querySelector('form[action="/scores/search/"]');
    assert.ok(form);assert.equal(form.method,'get');assert.ok(form.querySelector('input[name=q]'));
    for(const href of ['/scores/library/','/scores/open/','/scores/sources/','/scores/repertoire-index/','/scores/events/','/scores/orchestras/','/scores/community/','/scores/tools/','/scores/planner/'])assert.ok(d.querySelector(`a[href="${href}"]`),href);
    assert.ok(d.querySelector(`a[href="${discussion}"]`));
    assert.equal(d.querySelectorAll('.campus-frontdesk').length,0);
    assert.equal(d.querySelectorAll('.campus-four').length,1);
    assert.ok(d.querySelectorAll('.campus-editions a[href^="/scores/work/"]').length>=3);
    const directory = page('/scores/orchestras/');
    try {
      const cardPaths = doc => [...doc.querySelectorAll('article h3 a[href^="/scores/orchestras/"]')]
        .map(link => new URL(link.href).pathname);
      const directoryCards = directory.window.document.querySelector('#orchestra-list');
      const homeCards = d.querySelector('.campus-orchestra-grid');
      assert.deepEqual(cardPaths(homeCards), cardPaths(directoryCards));
      assert.ok(d.querySelector('.campus-hero-actions a[href="/scores/community/"]'));
      assert.ok(d.querySelector('.campus-hero-actions a[href="/scores/events/"]'));
    } finally {
      directory.window.close();
    }

    assert.ok(d.querySelector('.campus-hero-photo img[width][height][alt]'));
    const frames = [...d.querySelectorAll('.campus-hero-photo [data-photo-frame]')];
    assert.deepEqual(frames.map(frame => frame.dataset.ensemble),
      ['ustc-nmou', 'npu-folk-orchestra', 'ucas-ethnic-orchestra', 'hzau-xinxian-orchestra', 'tsinghua-folk-orchestra']);
    for (const frame of frames) assert.ok(frame.querySelector('a[href="/scores/orchestras/' + frame.dataset.ensemble + '/"]'));
    assert.equal(frames[0].hidden, false);
    assert.match(frames[0].querySelector('img').getAttribute('src'), /\/assets\/images\/music\/nmou-/);
    assert.equal(frames[4].querySelector('img').getAttribute('data-photo-src'),
        '/scores/orchestras/contributions/tsinghua-folk-orchestra/media/ensemble.jpg');
    assert.ok(frames.slice(1).every(frame => frame.hidden && frame.querySelector('img[data-photo-src]')));
    assert.ok(d.querySelector('.campus-hero-photo [data-photo-controls][hidden]'));
  }finally{dom.window.close();}
});
test('English welcome has its own language and contribution paths',()=>{
  const dom=page('/scores/en/');try{
    const d=dom.window.document;
    assert.equal(d.documentElement.lang,'en');
    assert.equal(d.querySelector('h1').textContent,'Guoyue Together');
    assert.equal(d.querySelector('link[hreflang=zh-CN]').href,origin+'/scores/');
    assert.match(d.querySelector('#join a[href^="mailto:"]').href,/time%20zone|time\+zone/);
  }finally{dom.window.close();}
});
test('English score and concert paths distinguish access, language and local time',()=>{
  const dom=page('/scores/en/');try{
    const d=dom.window.document;
    for(const href of ['/scores/arrangements/licensed/','/scores/open/','/scores/library/','/scores/events/','/scores/campus-events/']){
      const link=d.querySelector(`main a[href="${href}"]`);
      assert.ok(link,href);assert.equal(link.hreflang,'zh-CN');
      const copy=link.closest('article')?.textContent||link.textContent;
      assert.match(copy,/Chinese/,href);
    }
    assert.match(d.querySelector('[data-english-score-paths] a[href="/scores/arrangements/licensed/"]').closest('article').textContent,/licence|terms/);
    assert.match(d.querySelector('[data-english-score-paths] a[href="/scores/open/"]').closest('article').textContent,/original site/);
    assert.match(d.querySelector('[data-english-score-paths] a[href="/scores/library/"]').closest('article').textContent,/password/);
    assert.match(d.querySelector('main a[href="/scores/events/"]').textContent,/UTC\+8/);
    assert.match(d.querySelector('main a[href="/scores/campus-events/"]').textContent,/archives|past performances/);
    const email=JSON.parse(fs.readFileSync(path.join(root,'scores/community/config.json'),'utf8')).email;
    const fallback=d.querySelector('[data-english-email]');
    assert.equal(fallback.textContent,email);assert.equal(fallback.getAttribute('href'),'mailto:'+email);
    const template=new URL(d.querySelector('#join a[href^="mailto:"]').href);
    assert.equal(template.pathname,email);
    assert.match(template.searchParams.get('body'),/time zone/);
    assert.match(template.searchParams.get('body'),/permissions/);
  }finally{dom.window.close();}
});

test('English ensemble shortcuts follow the published roster and reuse supplied names',()=>{
  const settings=JSON.parse(fs.readFileSync(path.join(root,'scores/orchestras/data.json'),'utf8'));
  const expected=new Map(settings.orchestras.map(profile=>[profile.slug,profile]));
  const directory=path.join(root,'scores/orchestras/contributions');
  const slugs=settings.pilotOnly?settings.pilotContributions||[]:fs.readdirSync(directory,{withFileTypes:true}).filter(entry=>entry.isDirectory()).map(entry=>entry.name);
  for(const slug of slugs){
    const file=path.join(directory,slug,'profile.json');if(!fs.existsSync(file))continue;
    const profile=JSON.parse(fs.readFileSync(file,'utf8'));
    if(profile.state==='ready'&&!expected.has(slug))expected.set(slug,profile);
  }
  const dom=page('/scores/en/');try{
    const links=[...dom.window.document.querySelectorAll('[data-english-ensembles] h3 a')];
    assert.deepEqual(links.map(link=>link.getAttribute('href')),[...expected.keys()].map(slug=>`/scores/orchestras/${slug}/`));
    for(const [slug,profile]of expected){
      const link=links.find(link=>link.getAttribute('href')===`/scores/orchestras/${slug}/`);
      assert.equal(link.textContent,profile.name);assert.equal(link.lang,'zh-CN');assert.equal(link.hreflang,'zh-CN');
      const card=link.closest('article');assert.equal(card.querySelector('p[lang="zh-CN"]').textContent,profile.city);
      assert.equal(card.querySelector('p[lang="en"]')?.textContent||'',profile.englishName||'');
      assert.match(card.textContent,/Profile in Chinese/);
    }
  }finally{dom.window.close();}
});

test('score publication, availability and permission have distinct sourced labels',()=>{
  const catalogue=page('/scores/sources/publication/');
  const published=page('/scores/work/guhuai-xungen/');
  const seasons=page('/scores/work/siji-zuqu/');
  const grasslands=page('/scores/work/caoyuan-kuangxiang/');
  const unverified=page('/scores/work/dongbei-mixed/');
  try {
    const d=catalogue.window.document;
    assert.equal(d.querySelectorAll('#hkco [data-entry]').length,30);
    assert.equal(d.querySelectorAll('#hkco a[href$=".pdf"]').length,30);
    assert.ok(d.querySelector('#hkco a[href^="https://www.hkco.org/"]'));
    assert.ok(d.querySelector('a[href^="https://www.schott-music.com/"]'));
    assert.match(d.querySelector('#hkco').textContent,/仅限教育及音乐推广/);
    assert.equal(d.querySelectorAll('#sco [data-entry]').length,6);
    assert.equal(new Set([...d.querySelectorAll('#sco [data-entry] h3 a')].map(link=>link.href)).size,6);
    for (const card of d.querySelectorAll('#sco [data-entry]')) {
      assert.match(card.dataset.scope,/可公开检索.*已出版.*新加坡华乐团/);
      assert.match(card.textContent,/ISMN/);
      assert.ok(card.querySelector('a[href^="https://sco.com.sg/wp-content/"]'));
    }
    assert.match(grasslands.window.document.querySelector('a[href*="03-06013A"]').textContent,/33 页/);
    assert.match(grasslands.window.document.body.textContent,/已出版.*06\/013A/s);
    assert.match(seasons.window.document.querySelector('a[href*="DF12AA92E53F8A58"]').textContent,/出版目录/);
    const search = d.querySelector('[data-filters] input');
    const scope = d.querySelector('[data-filters] select[name=scope]');
    catalogue.window.eval(fs.readFileSync(path.join(root,'scores/filters.js'),'utf8'));
    scope.value='已出版';
    search.value='草原狂想';
    search.dispatchEvent(new catalogue.window.Event('input',{bubbles:true}));
    assert.deepEqual([...d.querySelectorAll('[data-entry]:not([hidden]) h3')].map(node=>node.textContent),['草原狂想']);
    assert.match(published.window.document.body.textContent,/已出版.*音乐作品选集/s);
    const unverifiedEvidence = [...unverified.window.document.querySelectorAll('main section')]
      .find(section => section.querySelector('h2')?.textContent === '原谱出处与许可');
    assert.ok(unverifiedEvidence);
    assert.match(unverifiedEvidence.textContent,/出版情况\s*原谱的出版版次还在核对/);
    assert.match(unverifiedEvidence.textContent,/怎样查阅与使用.*用于商业用途前，请向对应谱本的权利人确认/s);
  } finally {
    catalogue.window.close();
    published.window.close();
    seasons.window.close();
    grasslands.window.close();
    unverified.window.close();
  }
});
test('all new pages have real links, unique IDs and native keyboard navigation',()=>{
  for(const route of routes){
    const dom=page(route);try{
      const d=dom.window.document;
      assert.equal(d.querySelectorAll('h1').length,1,route);
      assert.equal(d.querySelector('link[rel=canonical]').href,origin+route);
      const ids=[...d.querySelectorAll('[id]')].map(x=>x.id);assert.equal(ids.length,new Set(ids).size,route);
      assert.ok(d.querySelector('details.campus-nav-more>summary'));
      for(const a of d.querySelectorAll('a[href]')){
        const u=new URL(a.href);
        if(u.origin!==origin)continue;
        const file=path.join(root,u.pathname,u.pathname.endsWith('/')?'index.html':'');
        assert.ok(fs.existsSync(file),`${route}: ${u.pathname}`);
        if(u.hash){const target=new JSDOM(fs.readFileSync(file,'utf8'));try{assert.ok(target.window.document.getElementById(decodeURIComponent(u.hash.slice(1))),`${route}: ${u.pathname}${u.hash}`);}finally{target.window.close();}}
      }
    }finally{dom.window.close();}
  }
});
test('sharing works without JavaScript and does not imply an upload endpoint',()=>{
  const dom=page('/scores/community/share/');try{
    const d=dom.window.document;
    assert.ok(d.querySelector('a[href^="mailto:"]'));
    assert.ok(d.querySelector(`a[href="${discussion}/new?category=show-and-tell"]`));
    assert.equal(d.querySelector('fieldset').disabled,true);
    assert.equal(d.querySelector('[data-draft-submit]').hidden,true);
    assert.equal(d.querySelectorAll('input[type=file]').length,0);
    assert.ok(d.querySelector('a[href="/scores/community/share-template.txt"]'));
    assert.match(d.body.textContent,/登录|GitHub/);
  }finally{dom.window.close();}
});
test('event drafts prefill and remain local; edits invalidate the old draft',()=>{
  const dom=page('/scores/community/share/');try{
    const w=dom.window,d=w.document;w.history.replaceState({},'', '?type=event#share-draft');
    const outbound=[];w.fetch=(...a)=>{outbound.push(a);throw Error('No network');};w.XMLHttpRequest.prototype.open=function(...a){outbound.push(a);throw Error('No network');};
    w.Storage.prototype.setItem=function(...a){outbound.push(a);};
    w.eval(source);
    const form=d.querySelector('[data-community-draft]');assert.equal(form.querySelector('fieldset').disabled,false);
    assert.equal(form.elements.namedItem('分享类型').value,'演出线索');
    for(const [name,value] of Object.entries({'作品名称':'测试音乐会','公开来源链接':'https://example.edu/concert','内容简介':'学校公开演出，时间地点见原公告。','来源与分享范围':'学校主办方公开公告'}))form.elements.namedItem(name).value=value;
    form.elements.namedItem('来源确认').checked=true;
    const event=new w.Event('submit',{bubbles:true,cancelable:true});form.dispatchEvent(event);assert.ok(event.defaultPrevented);
    assert.equal(form.querySelector('[data-draft-result]').hidden,false);
    assert.match(form.querySelector('[data-draft-text]').value,/演出线索/);
    assert.ok(form.querySelector('[data-draft-mail]').href.startsWith('mailto:'));
    assert.match(form.querySelector('[data-draft-status]').textContent,/草稿已准备好/);
    assert.equal(d.activeElement, form.querySelector('[data-draft-heading]'));
    form.elements.namedItem('作品名称').dispatchEvent(new w.Event('input',{bubbles:true}));
    assert.equal(form.querySelector('[data-draft-result]').hidden,true);
    assert.equal(form.querySelector('[data-draft-mail]').hasAttribute('href'),false);
    assert.equal(outbound.length,0);
  }finally{dom.window.close();}
});
test('first-hand experience needs no source link; event links and private details stay separate',async()=>{
  const dom=page('/scores/community/share/');
  try {
    const {window:w}=dom;
    const d=w.document;
    w.history.replaceState({},'', '?type=rehearsal#share-draft');
    w.eval(source);
    const form=d.querySelector('[data-community-draft]');
    const fields=form.elements;
    const title=fields.namedItem('作品名称'), link=fields.namedItem('公开来源链接');
    const body=fields.namedItem('内容简介'), attribution=fields.namedItem('来源与分享范围');
    title.value='声部分开练'; body.value='每个声部先跟节拍器对齐。'; attribution.value='本团团员经验';
    fields.namedItem('回复方式').value='test-recipient@example.invalid';
    fields.namedItem('来源确认').checked=true;
    assert.equal(link.required,false);
    form.requestSubmit();
    const preview=form.querySelector('[data-draft-text]');
    assert.match(preview.value,/跟节拍器对齐/);
    assert.doesNotMatch(preview.value,/example.invalid/);
    assert.match(form.querySelector('[data-draft-private-text]').value,/example.invalid/);
    form.querySelector('[data-copy-draft]').click();
    await new Promise(resolve=>setImmediate(resolve));
    assert.equal(d.activeElement,preview);
    assert.equal(preview.selectionEnd,preview.value.length);
    const kind=fields.namedItem('分享类型');
    kind.value='演出线索'; kind.dispatchEvent(new w.Event('change',{bubbles:true}));
    assert.ok(link.required);
    assert.ok(form.querySelector('[data-draft-result]').hidden);
    link.value='学校发布会'; form.requestSubmit();
    assert.match(link.validationMessage,/https/);
    link.value='https://example.edu/concert'; link.dispatchEvent(new w.Event('input',{bubbles:true}));
    form.requestSubmit();
    assert.match(preview.value,/example.edu/);
  } finally { dom.window.close(); }
});
test('native nav keeps its focus target visible after focus, Escape and resize',()=>{
  const dom=page('/scores/');try{
    const w=dom.window,d=w.document;
    const menu=d.querySelector('.campus-nav-more');
    const summary=menu.querySelector('summary');
    const scrolls=[];
    summary.scrollIntoView=options=>scrolls.push(options);
    w.eval(fs.readFileSync(path.join(root,'scores/community/campus-nav.js'),'utf8'));
    summary.focus();
    assert.equal(scrolls.length,1);
    assert.equal(scrolls[0].inline,'nearest');
    assert.equal(scrolls[0].block,'nearest');
    menu.open=true;
    menu.querySelector('a').focus();
    d.dispatchEvent(new w.KeyboardEvent('keydown',{key:'Escape',bubbles:true}));
    assert.equal(menu.open,false);assert.equal(d.activeElement,summary);
    assert.ok(scrolls.length>1);
    const before=scrolls.length;
    w.dispatchEvent(new w.Event('resize'));
    assert.equal(scrolls.length,before+1);
    d.querySelector('a.skip[href="#main"]').focus();
    w.dispatchEvent(new w.Event('resize'));
    assert.equal(scrolls.length,before+1);
  }finally{dom.window.close();}
});
test('the campus pilot links the ensemble archives and offers the campus subscription',()=>{
  const dom=page('/scores/campus-events/');
  try {
    const w=dom.window,d=w.document;
    const groups=['ustc-nmou','npu-folk-orchestra'];
    for (const slug of groups) {
      assert.ok(d.querySelector(`#campus-archive a[href="/scores/orchestras/${slug}/"]`));
      assert.ok(d.querySelector(`#campus-archive a[href$="?orchestra=${slug}"]`));
    }
    assert.ok(d.querySelector('#campus-archive a[href="/scores/orchestras/ucas-ethnic-orchestra/#member-contribution"]'));
    assert.ok(d.querySelector('[data-campus-finder] [value="ucas-ethnic-orchestra"]'));
    w.eval(fs.readFileSync(path.join(root,'scores/campus-events/campus-events.js'),'utf8'));
    assert.equal(d.querySelector('[data-campus-filter]').hidden,false);
    assert.ok(d.querySelector('[data-campus-subscribe]'));
    assert.ok(fs.existsSync(path.join(root,'scores/campus-events/calendar.ics')));
    assert.ok(fs.existsSync(path.join(root,'scores/campus-events/ics/ucas-ethnic-orchestra.ics')));
  } finally { dom.window.close(); }
});

test('forum has real board links, safely filters discussion titles and remembers a local signature',async()=>{
  const dom=page('/scores/community/');const {window:w}=dom;const d=w.document;
  try{
    assert.match(d.querySelector('#stories h2').textContent,/分享我的民乐故事/);
    assert.match(d.querySelector('#stories').textContent,/作者同意.*整理成册/);
    assert.equal(d.querySelectorAll('.forum-board').length,5);
    assert.ok(d.querySelector('#recent-topics a[href$="/discussions/35"]'));
    assert.ok(d.querySelector('a[href="/scores/guides/study/"]'));
    assert.ok(d.querySelector('#stories a[href*="/new?category="]'));
    const threads=[{number:35,title:'<img src=x> 我的民乐故事',category:'分享我的民乐故事',author:'Taitai2025',updated:'2026-11-30T02:35:00Z',replies:0}];
    const initial=d.querySelector('[data-forum-initial]');
    if(initial)initial.textContent=JSON.stringify({version:1,threads});
    w.AbortSignal=globalThis.AbortSignal;
    w.fetch=async url=>({ok:url.endsWith('/forum-snapshot.json'),json:async()=>({version:1,threads})});
    w.history.replaceState(null,'','?section=stories&q=故事');
    w.eval(fs.readFileSync(path.join(root,'scores/community/forum.js'),'utf8'));
    await new Promise(resolve=>setImmediate(resolve));
    assert.equal(d.querySelector('[data-forum-filter]').hidden,false);
    assert.match(d.querySelector('[data-forum-list] li').textContent,/<img src=x>/);
    assert.equal(d.querySelector('[data-forum-list] img'),null);
    const selector=d.querySelector('[data-forum-filter] select');
    selector.value='concerts';selector.dispatchEvent(new w.Event('input',{bubbles:true}));
    assert.equal(d.querySelectorAll('[data-forum-list] li').length,0);
    assert.match(w.location.search,/section=concerts/);
    const signature=d.querySelector('[data-signature-form]');
    for(const [key,value] of Object.entries({school:'国科大',instrument:'高音笙',nickname:'泰泰'}))signature.elements.namedItem(key).value=value;
    signature.dispatchEvent(new w.Event('submit',{bubbles:true,cancelable:true}));
    assert.equal(signature.querySelector('output').textContent,'国科大-高音笙-泰泰');
    assert.deepEqual(JSON.parse(w.localStorage.getItem('guoyue-forum-signature-v1')),['国科大','高音笙','泰泰']);
    signature.reset();
    assert.equal(w.localStorage.getItem('guoyue-forum-signature-v1'),null);
  }finally{dom.window.close();}
});

test('cover, archive, contribution workbench, English directory and filter order stay aligned',()=>{
  const order=['ustc-nmou','npu-folk-orchestra','ucas-ethnic-orchestra','hzau-xinxian-orchestra','tsinghua-folk-orchestra'];
  for(const [route,selector,key] of [
    ['/scores/','.campus-hero-photo [data-ensemble]','data-ensemble'],
    ['/scores/','.campus-orchestra-grid h3 a','href'],
    ['/scores/orchestras/','#orchestra-list article h3 a','href'],
    ['/scores/orchestras/','[data-photo-frame][data-ensemble]','data-ensemble'],
    ['/scores/en/','[data-english-ensembles] h3 a','href'],
    ['/scores/campus-events/','#campus-archive li a:first-child','href'],
    ['/scores/campus-events/','option','value'],
    ['/scores/repertoire-index/','option','value'],
    ['/scores/orchestras/workbench/','option','value']
  ]){
    const dom=page(route);
    try {
      const found=[...dom.window.document.querySelectorAll(selector)].map(a=>a.getAttribute(key)||'')
        .map(value=>order.find(slug=>value===slug||value.includes('/'+slug+'/'))).filter(Boolean);
      assert.deepEqual(found,order,route+' '+selector);
    } finally {dom.window.close();}
  }
});
test('campus archives support deep links, Han variants, date precision and group calendars',async()=>{
  const dom=page('/scores/campus-events/'); const w=dom.window, d=w.document;
  try {
    const group='tsinghua-folk-orchestra';
    w.history.replaceState(null,'','?orchestra='+group+'#announced-campus-events');
    for (const file of ['search-han.js','campus-events/campus-events.js']) {
      w.eval(fs.readFileSync(path.join(root,'scores',file),'utf8'));
    }
    const {orchestra,archive,q}=d.querySelector('[data-campus-filter]').elements;
    const visible=()=>[...d.querySelectorAll('[data-campus-event]')].filter(e=>!e.hidden);
    const fire=(el,type='change')=>el.dispatchEvent(new w.Event(type,{bubbles:true}));
    assert.equal(orchestra.value,group);
    assert(visible().length>=12);
    assert(visible().every(e=>e.dataset.campusEvent===group));
    assert(visible().some(e=>e.textContent.includes('百年弦歌')));
    const camp=visible().find(e=>e.textContent.includes('天涯共此时'));
    assert(camp && camp.textContent.includes('2025年7月'));
    assert.equal(camp.dataset.campusDate,'');
    q.value='中外青年国乐交流营';fire(q,'input');
    assert(visible().includes(camp));
    const feed=d.querySelector('[data-campus-download]');
    assert.equal(new URL(feed.href).pathname,'/scores/campus-events/ics/'+group+'.ics');
    assert.equal(d.querySelector('[data-campus-subscribe]').protocol,'webcal:');
    q.value='花好月圓';fire(q,'input');
    assert(visible().length>0&&visible().length<12);
    assert.equal(new URL(w.location.href).searchParams.get('q'),q.value);
    archive.checked=false;fire(archive);
    assert.equal(visible().length,0);
    assert.match(d.querySelector('[data-campus-status]').textContent,/包含往期/);
    q.value='';archive.checked=true;orchestra.value='ustc-nmou';fire(orchestra);
    assert(visible().length>0&&visible().every(e=>e.dataset.campusEvent==='ustc-nmou'));
    assert.equal(d.querySelector('[data-campus-feed]').hidden,true);
    d.querySelector('[data-campus-filter]').reset();
    await new Promise(resolve=>w.setTimeout(resolve,10));
    assert.equal(visible().length,d.querySelectorAll('[data-campus-event]').length);
    assert.equal(d.activeElement,q);
    assert.equal(d.querySelector('[data-campus-feed]').hidden,false);
    assert.equal(new URL(feed.href).pathname,'/scores/campus-events/calendar.ics');
  } finally {w.close();}
});
test('the lead stage, Tsinghua photograph and musical interlude are separate',()=>{
  const home=page('/scores/'),thu=page('/scores/orchestras/tsinghua-folk-orchestra/');
  try{
    const d=home.window.document,profile=thu.window.document;
    const photo=doc=>doc.querySelector('meta[property="og:image"]').content;
    assert.equal(new URL(photo(d)).pathname,d.querySelector('.campus-hero-photo img').getAttribute('src'));
    assert.equal(new URL(photo(profile)).pathname,'/scores/orchestras/contributions/tsinghua-folk-orchestra/media/ensemble.jpg');
    assert.equal(profile.querySelector('h1').textContent,'清华大学学生艺术团民乐队');
    for(const text of ['1924','中乐部','2013','连续九届','卡内基音乐厅','百年弦歌','中外青年国乐交流营'])assert(profile.body.textContent.includes(text),text);
    assert.equal(d.querySelectorAll('audio[autoplay]').length,0);
    assert.match(d.querySelector('#listen noscript').textContent,/Sound/);
    assert.equal(d.querySelectorAll('script[src*="soundscape.js"]').length,1);
    for(const name of ['spring.mp3','pluck.mp3','river.webp','river-tall.webp','river-mid.webp'])
      assert(fs.statSync(path.join(root,'scores/sound',name)).size>2000);
  }finally{ home.window.close();thu.window.close(); }
});

test('a late schedule keeps the music in view and respects search focus',async()=>{
  const cover=fs.readFileSync(path.join(root,'scores/community/cover.js'),'utf8');
  for(const [top,anchored,expected] of [[0,false,416],[.4375,false,416],[-95,false,416],[0,true,0],[860,false,0]]){
    const {window:w}=page('/scores/');
    try{
      const d=w.document,art=d.getElementById('listen'),search=d.getElementById('home-q');
      const sheet=d.createElement('section');
      sheet.className='ink-concert';art.append(sheet);
      w.history.replaceState(null,'','/scores/#listen');
      Object.defineProperty(d,'hidden',{value:false});
      if(top!==0)search.focus();
      let correction=0;
      w.scrollBy=options=>{correction+=options.top;};
      art.getBoundingClientRect=()=>({top:top+(!anchored && d.querySelector('[data-front-schedule] ol')?416:0)});
      w.fetch=async()=>({ok:true,json:async()=>({events:[
        {id:'event-abc',title:'专场音乐会',city:'北京',venue:'音乐厅',starts:['2099-03-03T19:30+08:00']}
      ]})});
      w.eval(cover);
      w.dispatchEvent(new w.Event('pageshow'));
      await new Promise(done=>setImmediate(done));
      assert.equal(d.querySelector('[data-front-schedule] strong')?.textContent,'专场音乐会');
      assert.equal(correction,expected);
      assert.equal(d.activeElement,top===0?sheet:search);
    }finally{ w.close(); }
  }
});

test('seven painted scores have playable instruments, mobile artwork and no autoplay',()=>{
  const {window:w}=page('/scores/');
  const d=w.document;
  try{
    const code=name=>fs.readFileSync(path.join(root,'scores',name),'utf8');
    const exists=name=>assert(fs.statSync(path.join(root,'scores',name)).size>400,name);
    const expected=['spring','rain','dragon','harvest','dunes','snow','lantern'];
    w.requestAnimationFrame=()=>1;
    w.IntersectionObserver=class {observe(){}};
    w.matchMedia=()=>({matches:false});
    w.HTMLDialogElement.prototype.showModal=function(){this.open=true};
    w.HTMLDialogElement.prototype.close=function(){this.open=false;this.dispatchEvent(new w.Event('close'))};
    const requested=[];
    w.fetch=async url=>{requested.push(url);throw Error('unexpected fetch')};
    w.HTMLMediaElement.prototype.play=function(){requested.push(this.src);return Promise.resolve()};
    w.eval(code('community/soundscape.js'));
    assert.equal(d.querySelectorAll('.ink-keyboard button').length,5);
    assert(d.querySelector('.stage-listen [data-try]'));
    d.querySelector('.stage-listen [data-show]').click();
    d.querySelector('.ink-concert [data-gallery]').click();
    assert.equal(d.querySelectorAll('dialog.scroll-picker [data-page]').length,7);
    d.dispatchEvent(new w.KeyboardEvent('keydown',{key:'2',bubbles:true}));
    assert.equal(d.querySelectorAll('[data-strike]').length,0);
    d.querySelector('.scroll-picker [data-leave]').click();
    for(const key of expected){
      exists('landscape/views/'+key+'.webp');
      exists('landscape/audio/'+key+'-air.mp3');
      exists((key==='spring'?'sound/':'landscape/audio/')+key+'.mp3');
      for(const [folder,registry] of [['art','GuoyueScenes'],['studio','GuoyueInstruments']]){
        w.eval(code('landscape/'+folder+'/'+key+'.js'));
        const factory=w[registry][key];
        assert.equal(typeof factory,'function');
        for(const ratio of [.45,.87,1,1.6,2.4,3.5]){
          for(const file of factory.assets(ratio)){
            assert.match(file,/^[a-z0-9-]+\.(webp|png|svg)$/);
            exists((file.startsWith('river')?'sound/':'landscape/'+folder+'/')+file);
          }
        }
      }
    }
    for(const clip of ['bow','heart','skin','rim','sticks','sticks-double','gong','flute','ruan','qin','harmonic','lute']){
      exists('landscape/audio/'+clip+'.mp3');
    }
    w.eval(code('landscape/atelier.js'));
    assert.equal(typeof w.GuoyueAtelier,'function');
    assert.deepEqual(requested,[]);
  }finally{w.close()}
});
