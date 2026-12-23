import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import path from 'node:path';
import {JSDOM, VirtualConsole} from 'jsdom';
const root=path.resolve(path.dirname(fileURLToPath(import.meta.url)),'..');
const html=readFileSync(path.join(root,'scores/events/index.html'),'utf8');
const searchHan=readFileSync(path.join(root,'scores/search-han.js'),'utf8');
const code=searchHan+'\n'+readFileSync(path.join(root,'scores/events/calendar.js'),'utf8');
const published=JSON.parse(readFileSync(path.join(root,'scores/events/calendar.json'),'utf8'));
const archive = readFileSync(path.join(root,'scores/events/programmes/index.html'),'utf8');
const archiveData = JSON.parse(readFileSync(path.join(root,'scores/events/data.json'),'utf8'));
const errors=[];const vc=new VirtualConsole();vc.on('jsdomError',e=>errors.push(e.message));
const dom=new JSDOM(html,{url:'https://taitai2025.github.io/scores/events/',runScripts:'outside-only',virtualConsole:vc});
const w=dom.window, RealDate=Date;

// First check that the published page and download metadata describe the same
// snapshot. Exercise clock boundaries against fixed programmes, since a weekly
// refresh will advance verification dates and remove completed programmes.
const archiveDom = new JSDOM(archive);
const archiveDocument = archiveDom.window.document;
assert.equal(archiveDocument.querySelector('link[rel="canonical"]').href,
  'https://taitai2025.github.io/scores/events/programmes/');
assert.equal(archiveDocument.querySelectorAll('.calendar-archive-card[id]').length, archiveData.events.length);
for (const event of archiveData.events) {
  const card = archiveDocument.getElementById(event.id);
  assert.ok(card, event.title);
  assert.equal(card.querySelector('h3').textContent, event.title);
  assert.equal(card.querySelector('.actions a').href, event.sourceUrl);
  assert.deepEqual([...card.querySelectorAll('time')].map(time => time.dateTime), event.starts);
}
archiveDom.window.close();
const archiveFilter = new JSDOM(archive, {url:'https://taitai2025.github.io/scores/events/programmes/',runScripts:'outside-only'});
try {
  const {window} = archiveFilter;
  const doc = window.document;
  window.eval(searchHan+'\n'+readFileSync(path.join(root,'scores/filters.js'),'utf8'));
  const form = doc.querySelector('#programme-find');
  const visible = () => [...doc.querySelectorAll('[data-entry]:not([hidden])')];
  const update = (input,value) => { input.value=value; input.dispatchEvent(new window.Event('input',{bubbles:true})); };
  const keyword = form.querySelector('input[type="search"]');
  assert.equal(visible().length,archiveData.events.length);
  const harbin = archiveData.events.find(event=>event.title.includes('东北印象'));
  update(keyword,'哈尔滨 东北印象');
  assert.deepEqual(visible().map(card=>card.id),[harbin.id]);
  update(form.elements.namedItem('city'),'深圳');
  assert.equal(visible().length,0);
  assert.ok([...doc.querySelectorAll('[data-filter-group]')].every(section=>section.hidden));
  assert.equal(doc.querySelector('[data-filter-empty]').hidden,false);
  form.reset();
  await new Promise(resolve=>window.setTimeout(resolve,0));
  assert.equal(visible().length,archiveData.events.length);
  assert.equal(window.location.search,'');
} finally { archiveFilter.window.close(); }
const publishedCards = [...w.document.querySelectorAll('[data-event]')];
assert.deepEqual(publishedCards.map(card => card.dataset.event), published.events.map(event => event.id));
for (const [index, card] of publishedCards.entries()) {
  const event = published.events[index];
  assert.equal(card.id, event.id, 'concert links from the home page must land on a stable anchor');
  assert.deepEqual(JSON.parse(card.dataset.starts), event.starts);
  assert.equal(card.querySelector('[data-next-start]').dateTime, event.starts[0]);
  assert.equal(card.querySelector('h2 a').href, event.sourceUrl);
  if (event.scheduleCheck) assert.ok([...card.querySelectorAll('a')].some(a => a.href === event.scheduleCheck.url));
  assert.equal(card.dataset.verified, event.verifiedAt.slice(0, 10));
  assert.equal(card.dataset.review, event.reviewState);
  if (event.sourceTitle) assert.ok(card.dataset.search.includes(event.sourceTitle), event.title);
  assert.equal(card.querySelector('[data-programme-link]').getAttribute('href'),
    '/scores/events/programmes/#' + event.id);
  assert.equal(card.dataset.sourceChannel, event.sourceChannel ?? 'organizer');
}

const programmes = [
  ['central', '长乐未央', '北京', '中央民族乐团', ['2026-12-11T19:30+08:00']],
  ['torch', '薪火相傳', '香港', '香港中樂團', ['2026-12-18T20:00+08:00', '2026-12-19T17:00+08:00']],
  ['bay', '南风雅乐', '香港', '香港中樂團', ['2026-12-18T21:00+08:00']],
  ['next-afternoon', '明日下午场', '北京', '测试乐团', ['2026-12-19T14:30+08:00']],
  ['henan', '浩浩中原', '乌鲁木齐', '河南民族乐团', ['2026-12-03T21:00+08:00']],
  ['chengdu', '乐舞盛世', '成都', '成都民族乐团', ['2026-12-10T19:30+08:00'], 'ticketing'],
  ['chongqing', '重庆民族乐团新年音乐会', '重庆', '重庆民族乐团', ['2026-12-27T19:30+08:00'], 'ticketing'],
  ['macao', '盛乐', '澳门', '澳门中乐团', ['2027-01-01T20:00+08:00', '2027-01-15T20:00+08:00']],
];
const data = {events: programmes.map(([slug, title, city, performer, starts, sourceChannel = 'organizer']) => ({
  id: 'fixture-' + slug, title, city, performer, starts, sourceChannel,
  kind: '民族管弦乐', venue: city + '音乐厅',
  verifiedAt: '2026-11-30T12:00+08:00', reviewState: 'source-verified',
  sourceName: '测试公告', sourceUrl: 'https://example.org/calendar/' + slug,
}))};
const revised = data.events.find(event => event.id === 'fixture-macao');
revised.sessionRevisions = {[revised.starts[0]]: {uidStart: '2027-01-01T19:30+08:00', sequence: 2}};
w.document.querySelector('#event-list').innerHTML = data.events.map(event => {
  const sessions = event.starts.map(start => '<li><time datetime="' + start + '">' + start + '</time>'
    + (event.starts.length > 1 ? '<button type="button" data-calendar-session="' + start + '" hidden>下载这场</button>' : '')
    + '</li>').join('');
  return '<article data-starts=\'' + JSON.stringify(event.starts) + '\' data-event="' + event.id
    + '" data-city="' + event.city + '" data-source-channel="' + event.sourceChannel
    + '" data-verified="' + event.verifiedAt.slice(0, 10) + '" data-review="' + event.reviewState
    + '" data-kind="' + event.kind + '" data-search="' + event.title + ' ' + event.performer + ' ' + event.city
    + '"><div class="calendar-date"><span></span><strong></strong></div><span class="calendar-check"></span>'
    + '<h2>' + event.title + '</h2><p>' + event.performer + '</p><ul class="calendar-sessions">'
    + sessions + '</ul><a href="ics/' + event.id + '.ics" data-calendar-download download>下载这台演出的日历</a>'
    + '<span data-calendar-review hidden></span></article>';
}).join('');
const cityFilter = w.document.querySelector('#event-filters select[name="city"]');
for (const city of new Set(data.events.map(event => event.city))) {
  if (![...cityFilter.options].some(option => option.value === city)) cityFilter.add(new w.Option(city));
}
let wallTime='2026-11-30T04:00:00Z';
w.Date=class extends RealDate {
  constructor(...args) { super(...(args.length ? args : [wallTime])); }
  static now() { return RealDate.parse(wallTime); }
};
w.TextEncoder=TextEncoder;
let metadataAttempts = 0;
w.fetch = async () => {
  metadataAttempts += 1;
  return metadataAttempts === 1 ? {ok: false} : {ok: true, json: async () => data};
};
let blob=null;w.URL.createObjectURL=b=>{blob=b;return 'blob:test'};w.URL.revokeObjectURL=()=>{};w.HTMLAnchorElement.prototype.click=function(){};
const subscriptionAddress = w.document.querySelector('#calendar-subscription-address');
const subscriptionCopy = w.document.querySelector('#calendar-subscription-copy');
const subscriptionFeedback = w.document.querySelector('#calendar-subscription-feedback');
assert.equal(subscriptionAddress.value, 'https://taitai2025.github.io/scores/events/calendar.ics');
assert.equal(subscriptionAddress.readOnly, true);
assert.equal(subscriptionCopy.hidden, true);
assert.equal(w.document.querySelector('[data-national-subscribe]').protocol, 'webcal:');
let copied = null;
let rejectCopy = false;
Object.defineProperty(w.navigator, 'clipboard', {value: {
  async writeText(value) {
    if (rejectCopy) throw new Error('clipboard denied');
    copied = value;
  },
}});
w.eval(code);await new Promise(r=>setImmediate(r));
const retry = w.document.querySelector('#calendar-export-retry');
const retryFeedback = w.document.querySelector('#calendar-export-feedback');
const filteredDownload = w.document.querySelector('#export-filtered');
assert.equal(metadataAttempts, 1);
assert.equal(retry.hidden, false);
assert.equal(retryFeedback.hidden, false);
assert.equal(filteredDownload.disabled, true);
retry.focus();
retry.click();
await new Promise(r=>setImmediate(r));
assert.equal(metadataAttempts, 2);
assert.equal(retry.hidden, true);
assert.equal(retryFeedback.hidden, true);
assert.equal(filteredDownload.disabled, false);
assert.equal(w.document.activeElement, filteredDownload);
assert.equal(subscriptionCopy.hidden, false);
subscriptionCopy.click();
await new Promise(r=>setImmediate(r));
assert.equal(copied, subscriptionAddress.value);
assert.match(subscriptionFeedback.textContent, /已复制/);
rejectCopy = true;
subscriptionCopy.click();
await new Promise(r=>setImmediate(r));
assert.equal(w.document.activeElement, subscriptionAddress);
assert.match(subscriptionFeedback.textContent, /可手动复制/);
const form=w.document.querySelector('#event-filters');
const visible=()=>[...w.document.querySelectorAll('[data-event]')].filter(x=>!x.hidden);
const change=(name,value)=>{form.elements.namedItem(name).value=value;form.elements.namedItem(name).dispatchEvent(new w.Event('input',{bubbles:true}));};
assert.equal(form.hidden,false);
assert.equal(visible().length,data.events.length);
const dayButton = date => w.document.querySelector('[data-pick-day="' + date + '"]');
assert.equal(dayButton('2026-11-30').disabled, true);
w.document.querySelector('[data-month-step="1"]').click();
assert.equal(dayButton('2026-12-18').disabled, false);
assert.equal(dayButton('2026-12-17').disabled, true);
dayButton('2026-12-18').click();
assert.equal(visible().length, 2);
assert.equal(dayButton('2026-12-18').getAttribute('aria-pressed'), 'true');
assert.equal(new URL(w.location.href).searchParams.get('to'), '2026-12-18');
w.document.querySelector('[data-month-step="1"]').click();
assert.equal(visible().length, 1);
assert.equal(visible()[0].dataset.event, 'fixture-macao');
dayButton('2027-01-15').click();
assert.equal(visible()[0].querySelector('.calendar-date strong').textContent,'15');
dayButton('2027-01-15').click();
assert.equal(form.elements.from.value,'2027-01-01');
assert.equal(form.elements.to.value,'2027-01-31');
assert.equal(dayButton('2027-01-15').getAttribute('aria-pressed'),'false');
w.document.querySelector('[data-all-days]').click();
assert.equal(visible().length, data.events.length);
change('city','北京');assert(visible().length>0);assert(visible().every(x=>x.dataset.city==='北京'));
change('q','长乐未央');assert.equal(visible().length,1);assert(visible()[0].textContent.includes('中央民族乐团'));
change('q','北京　《长乐未央》');assert.deepEqual(visible().map(card=>card.dataset.event),['fixture-central']);
change('q','长乐未央 北京');assert.deepEqual(visible().map(card=>card.dataset.event),['fixture-central']);
change('q','definitely-no-concert');assert.equal(visible().length,0);assert.equal(w.document.querySelector('#event-empty').hidden,false);
change('q','');change('city','');change('period','custom');change('from','2026-12-18');change('to','2026-12-18');
assert(visible().every(x=>JSON.parse(x.dataset.starts).some(s=>s.startsWith('2026-12-18'))));
const torch=visible().find(x=>x.textContent.includes('薪火相傳'));
assert(torch);assert.equal([...torch.querySelectorAll('.calendar-sessions li')].filter(x=>!x.hidden).length,1);
change('from','2027-02-01');assert(w.document.querySelector('#event-status').textContent.includes('结束日期比开始日期更早'));
assert.equal(w.document.querySelector('#export-filtered').disabled,true);
change('from','2026-12-18');change('to','2026-12-19');
w.document.querySelector('#export-filtered').click();assert(blob);assert.equal(blob.type,'text/calendar;charset=utf-8');
const reader=new w.FileReader();const exported=await new Promise(resolve=>{reader.onload=()=>resolve(reader.result);reader.readAsText(blob)});
assert(exported.includes('BEGIN:VCALENDAR'));assert(exported.includes('DTSTART:20261218T120000Z'));assert(!exported.includes('DTEND:'));
assert(exported.includes('DTSTART:20261219T090000Z'));assert(!exported.includes('DTSTART:20270115'));
const exporter = w.document.querySelector('#export-filtered');
const card = id => w.document.querySelector('[data-event="'+id+'"]');
const badge = node => node.querySelector('.calendar-check').textContent;
const readBlob = async () => {
  assert(blob);
  return new Promise(resolve => {
    const fileReader = new w.FileReader();
    fileReader.onload = () => resolve(fileReader.result.replace(/\r\n[ \t]/g, ''));
    fileReader.readAsText(blob);
  });
};
form.reset();
await new Promise(resolve => w.setTimeout(resolve, 0));
for (const [id, keyword] of [['fixture-chengdu', '乐舞盛世'], ['fixture-chongqing', '重庆民族乐团']]) {
  change('q', keyword);
  assert.equal(visible().length, 1);
  assert.equal(badge(card(id)), '售票方公告已核验');
  blob = null;
  exporter.click();
  assert.match(await readBlob(), /^DESCRIPTION:售票方公告最后核验：/m);
}
change('q', '浩浩中原');
change('from', '2026-12-03');
change('to', '2026-12-03');
wallTime = '2026-12-03T12:59:59Z';
change('city', '乌鲁木齐');
assert.equal(visible().length, 1);
assert.equal(exporter.disabled, false);
wallTime = '2026-12-03T13:00:00Z';
blob = null;
exporter.click();
assert.equal(visible().length, 0);
assert.equal(exporter.disabled, true);
assert.equal(blob, null);

form.reset();
await new Promise(resolve => w.setTimeout(resolve, 0));
change('q', '盛乐');
change('from', '2027-01-01');
change('to', '2027-01-01');
const macao = card('fixture-macao');
const programFile = macao.querySelector('[data-calendar-download]');
assert.equal(programFile.textContent, '下载这台演出的日历');
assert.equal(programFile.getAttribute('href'), 'ics/fixture-macao.ics');
blob = null;
exporter.click();
const single = await readBlob();
assert.equal((single.match(/^BEGIN:VEVENT/gm) || []).length, 1);
assert.match(single, /^DTSTART:20270101T120000Z/m);
const firstSession = macao.querySelector('[data-calendar-session]');
const secondSession = macao.querySelectorAll('[data-calendar-session]')[1];
assert.equal(firstSession.hidden, false);
assert.equal(secondSession.hidden, true);
blob = null;
secondSession.click();
assert.equal(blob, null);
firstSession.click();
const chosenSession = await readBlob();
assert.equal((chosenSession.match(/^BEGIN:VEVENT/gm) || []).length, 1);
assert.match(chosenSession, /^DTSTART:20270101T120000Z/m);
assert.match(chosenSession, /^X-WR-CALNAME:国乐演出单场日历/m);
assert.match(chosenSession, /^UID:fixture-macao-202701011930@taitai2025.github.io/m);
assert.match(chosenSession, /^SEQUENCE:2/m);
assert.match(single, /^UID:fixture-macao-202701011930@taitai2025.github.io/m);
assert.match(single, /^SEQUENCE:2/m);

wallTime = '2026-12-14T15:59:59Z';
change('freshness', 'fresh');
assert.equal(visible().length, 1);
assert.equal(exporter.disabled, false);
assert.equal(programFile.hidden, false);
// Observe the calendar's decision, then suppress jsdom's navigation itself.
const programDownloadPrevented = () => {
  let prevented = false;
  programFile.addEventListener('click', event => {
    prevented = event.defaultPrevented;
    event.preventDefault();
  }, {once: true});
  programFile.dispatchEvent(new w.MouseEvent('click', {bubbles: true, cancelable: true}));
  return prevented;
};
assert.equal(programDownloadPrevented(), false);
wallTime = '2026-12-14T16:00:00Z';
// No filter change or page reload: the download click must recheck the clock.
assert.equal(programFile.hidden, false);
assert.equal(programDownloadPrevented(), true);
blob = null;
firstSession.click();
assert.equal(blob, null);
assert.equal(firstSession.hidden, true);
assert.equal(programFile.hidden, true);
assert.equal(badge(macao), '待再次核对');
assert.match(w.document.querySelector('#event-status').textContent, /需要再次核对/);
change('freshness', 'review');
assert.equal(visible().length, 1);
assert.equal(badge(macao), '待再次核对');
assert.equal(programFile.hidden, true);
assert.equal(exporter.disabled, true);
blob = null;
exporter.click();
assert.equal(blob, null);
// After a first session starts, sort cards by each programme's next session.
wallTime = '2026-12-18T12:30:00Z';
form.reset();
await new Promise(resolve => w.setTimeout(resolve, 0));
assert.deepEqual(visible().slice(0, 3).map(item => item.dataset.event),
  ['fixture-bay', 'fixture-next-afternoon', 'fixture-torch']);
assert.equal(card('fixture-torch').querySelector('.calendar-date strong').textContent, '19');
change('from', '2026-12-19'); change('to', '2026-12-19');
assert.deepEqual(visible().map(item => item.dataset.event),
  ['fixture-next-afternoon', 'fixture-torch']);
// Returning to a tab or from history must age a listing without touching the filters.
wallTime = '2026-12-19T08:59:58Z';
form.reset();
await new Promise(resolve => w.setTimeout(resolve, 0));
change('q', '薪火相傳');
assert.deepEqual(visible().map(item => item.dataset.event), ['fixture-torch']);
let documentHidden = true;
Object.defineProperty(w.document, 'hidden', {get: () => documentHidden});
w.document.dispatchEvent(new w.Event('visibilitychange'));
wallTime = '2026-12-19T09:00:02Z';
documentHidden = false;
w.document.dispatchEvent(new w.Event('visibilitychange'));
assert.equal(visible().length, 0);
wallTime = '2026-12-19T08:59:59Z';
w.dispatchEvent(new w.PageTransitionEvent('pageshow', {persisted: true}));
assert.deepEqual(visible().map(item => item.dataset.event), ['fixture-torch']);
wallTime = '2026-12-19T09:00:00Z';
w.dispatchEvent(new w.PageTransitionEvent('pageshow', {persisted: true}));
assert.equal(visible().length, 0);
assert.equal(exporter.disabled, true);
assert.equal(errors.length,0,errors.join('\n'));
dom.window.close();
console.log('Calendar UI: filters, source labels, same-day cutoff, stale imports including midnight download clicks, and program vs filtered downloads passed (offline DOM).');
