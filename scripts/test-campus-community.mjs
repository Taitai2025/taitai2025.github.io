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
    assert.ok(d.querySelector('.campus-hero-photo img[width][height][alt]'));
    assert.ok(d.querySelectorAll('.campus-hero-photo [data-photo-frame]').length >= 2);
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
    assert.match(unverified.window.document.body.textContent,/出版记录与公开获取方式待核/);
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
    assert.match(form.querySelector('[data-draft-status]').textContent,/尚未发送/);
    form.elements.namedItem('作品名称').dispatchEvent(new w.Event('input',{bubbles:true}));
    assert.equal(form.querySelector('[data-draft-result]').hidden,true);
    assert.equal(form.querySelector('[data-draft-mail]').hasAttribute('href'),false);
    assert.equal(outbound.length,0);
  }finally{dom.window.close();}
});
test('native nav closes with Escape and restores focus without remote calls',()=>{
  const dom=page('/scores/');try{
    const w=dom.window,d=w.document;w.eval(fs.readFileSync(path.join(root,'scores/community/campus-nav.js'),'utf8'));
    const menu=d.querySelector('.campus-nav-more');menu.open=true;
    d.dispatchEvent(new w.KeyboardEvent('keydown',{key:'Escape',bubbles:true}));
    assert.equal(menu.open,false);assert.equal(d.activeElement,menu.querySelector('summary'));
  }finally{dom.window.close();}
});
test('campus concert filters expose one ensemble calendar and keep past announcements available',()=>{
  const dom=page('/scores/campus-events/');
  try {
    const w=dom.window,d=w.document;
    const calendar='/scores/campus-events/ics/ubc-chinese-music-ensemble.ics';
    w.history.replaceState({},'', '?orchestra=ubc-chinese-music-ensemble');
    const DateConstructor=w.Date;
    w.Date=class extends DateConstructor {
      constructor(...args){super(...(args.length ? args : ['2026-11-30T08:00:00Z']));}
    };
    const form=d.querySelector('[data-campus-filter]');
    assert.ok(form.hidden);
    assert.ok(d.querySelector('#campus-archive a[href*=ubc-chinese-music-ensemble]'));
    w.eval(fs.readFileSync(path.join(root,'scores/campus-events/campus-events.js'),'utf8'));
    const visible=()=>[...d.querySelectorAll('[data-campus-event]:not([hidden])')].map(card=>card.querySelector('h3').textContent);
    assert.match(visible()[0],/2027 春季音乐会/);
    assert.equal(visible().length,1);
    assert.equal(d.querySelector('[data-campus-download]').href,origin+calendar);
    assert.equal(d.querySelector('[data-campus-subscribe]').href,'webcal://taitai2025.github.io'+calendar);
    assert.match(fs.readFileSync(path.join(root,calendar),'utf8'),/DTSTART:20270406T190000Z/);
    form.elements.namedItem('archive').checked=true;
    form.elements.namedItem('archive').dispatchEvent(new w.Event('change',{bubbles:true}));
    assert.equal(w.location.search,'?orchestra=ubc-chinese-music-ensemble&archive=1');
    assert.ok(visible().some(title=>title.includes('2026 春季音乐会')));
    form.elements.namedItem('orchestra').value='oxford-chinese-orchestra';
    form.elements.namedItem('orchestra').dispatchEvent(new w.Event('change',{bubbles:true}));
    assert.equal(visible().length,0);
    assert.match(d.querySelector('[data-campus-status]').textContent,/暂无/);
  } finally { dom.window.close(); }
});
