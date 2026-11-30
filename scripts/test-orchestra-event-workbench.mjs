import assert from 'node:assert/strict';
import {Blob} from 'node:buffer';
import {readFileSync} from 'node:fs';
import {test} from 'node:test';
import {JSDOM} from 'jsdom';

const root = new URL('../scores/orchestras/', import.meta.url);
const code = readFileSync(new URL('event-workbench.js',root),'utf8');
const html = readFileSync(new URL('workbench/index.html',root),'utf8');
const file = (slug,name) => JSON.parse(readFileSync(new URL(`contributions/${slug}/${name}.json`,root),'utf8'));
const turn = () => new Promise((resolve) => setImmediate(resolve));
const npu = 'npu-folk-orchestra';
const ustc = 'ustc-nmou';
const npuEvent = {
  id: `${npu}-fixture`, title:'测试音乐会', status:'completed', city:'西安', venue:'测试音乐厅',
  description:'用于检查本团资料修改与导出。', date:'2026-04-12', time:'19:30', dateLabel:'2026 年 4 月 12 日',
  utcOffset:'+08:00', programmeStatus:'selection', programme:[{title:'春节序曲',composer:'李焕之',note:'合奏'}],
  mediaIds:[], sourceLinks:[{label:'测试公开节目',url:'https://example.edu/test-concert'}], relatedIds:[]
};
function read(slug,name) {
  const original=file(slug,name);
  if (slug===npu && name==='events') original.events.push(structuredClone(npuEvent));
  return original;
}


function setup(slug = '', delay, mode = 'events') {
  const {window} = new JSDOM(html,{url:`https://taitai2025.github.io/scores/orchestras/workbench/?orchestra=${slug}&mode=${mode}`,runScripts:'outside-only'});
  const saves = new Map();
  let id = 0;
  window.TextEncoder = TextEncoder;
  window.Blob = Blob;
  window.URL.createObjectURL = (blob) => {
    const key = `blob:browser-${++id}`;
    saves.set(key,blob);
    return key;
  };
  window.URL.revokeObjectURL = (key) => saves.delete(key);
  window.fetch = async (url,options) => {
    const parsed = url.match(/^\/scores\/orchestras\/contributions\/([a-z-]+)\/(events|media|profile)\.json$/);
    assert.ok(parsed,'the editor fetches only its public archive');
    assert.equal(options.cache,'no-store');
    await delay?.(parsed[1],options.signal);
    return {ok:true,json:async () => read(parsed[1],parsed[2])};
  };
  window.eval(code);
  const find = (name) => window.document.getElementById(name);
  const form = find('event-form');
  function change(control,value) {
    control.value = value;
    control.dispatchEvent(new window.Event('change',{bubbles:true}));
  }
  return {window,find,form,fields:form.elements,change,submit:() => form.dispatchEvent(new window.Event('submit',{cancelable:true})),
    exported:async (file) => JSON.parse(await saves.get(find(`workbench-${file}-download`).getAttribute('href')).text())};
}

test('edited events keep original sources and related records, and link added media both ways', async () => {
  const {window,find,fields,change,submit,exported} = setup(npu);
  try {
    await turn();
    const archive = read(npu,'events');
    const original = archive.events.find((event) => event.id === npuEvent.id);
    change(find('edit-existing'),original.id);
    assert.equal(find('edit-existing').value,original.id);
    assert.equal(fields.utcOffset.value,'+08:00');
    assert.equal(find('workbench-programme-rows').children.length,original.programme.length);
    fields.sourceLabel.value = '校方補充公告';
    fields.sourceUrl.value = 'https://www.example.edu/updated-event';
    fields.mediaUrl.value = 'https://www.example.edu/programme';
    fields.mediaCaption.value = '新版公开节目单';
    fields.mediaCredit.value = '学校艺术中心';
    fields.mediaKind.value = 'programme';
    submit();
    assert.equal(find('workbench-result').hidden,false,find('workbench-form-feedback').textContent);
    assert.equal(find('workbench-branch').href,
      `https://github.com/Taitai2025/taitai2025.github.io/tree/orchestra/${npu}/scores/orchestras/contributions/${npu}`);
    const events = await exported('events');
    const media = await exported('media');
    const edited = events.events.find((event) => event.id === original.id);
    assert.deepEqual(edited.sourceLinks.slice(1),original.sourceLinks);
    assert.deepEqual(edited.programme,original.programme);
    assert.deepEqual(events.events.filter((event) => event.id !== original.id),archive.events.filter((event) => event.id !== original.id));
    assert.deepEqual(edited.mediaIds.slice(0,-1),original.mediaIds);
    assert.deepEqual(media.media.at(-1).eventIds,[original.id]);
    assert.equal(media.media.at(-1).id,edited.mediaIds.at(-1));
    assert.equal(media.media.at(-1).publicDisplayApproved,false);
    fields.title.dispatchEvent(new window.Event('input',{bubbles:true}));
    assert.equal(find('workbench-result').hidden,true);
    assert.equal(find('workbench-events-download').hasAttribute('href'),false);
  } finally {window.close();}
});

test('date ranges are usable, private links are refused by the form, and same-day duplicates remain one record', async () => {
  const {window,find,fields,change,submit,exported} = setup(ustc);
  try {
    await turn();
    function fill() {
      fields.title.value = '合奏春季活动校验';
      fields.dateLabel.value = '2027 年春季';
      fields.venue.value = '学校礼堂';
      fields.description.value = '具体日期以校方后续活动页为准。';
      fields.sourceLabel.value = '公开活动页';
      fields.sourceUrl.value = 'https://www.example.edu/activity';
    }
    fill();
    fields.sourceUrl.value = 'https://www.example.edu/activity?token=example';
    submit();
    assert.match(find('workbench-form-feedback').textContent,/临时授权参数/);
    assert.equal(find('workbench-result').hidden,true);
    fill();
    submit();
    const generated = (await exported('events')).events.at(-1);
    assert.equal(generated.date,null);
    assert.equal(generated.dateLabel,'2027 年春季');
    assert.equal(generated.utcOffset,undefined);
    change(find('edit-existing'),'');
    fill();
    submit();
    assert.match(find('workbench-form-feedback').textContent,/已存在/);
    assert.equal(find('workbench-result').hidden,true);
  } finally {window.close();}
});

test('switching ensembles while an earlier archive loads keeps the active team record', async () => {
  let release;
  const first = new Promise((resolve) => {release = resolve;});
  const {window,find,fields,change} = setup(npu,(slug) => slug === npu ? first : undefined);
  try {
    change(find('edit-orchestra'),ustc);
    await turn();
    assert.equal(fields.city.value,'合肥');
    release();
    await turn();
    assert.equal(fields.city.value,'合肥');
    const ids=[...find('edit-existing').options].slice(1).map((option) => option.value);
    assert.deepEqual(ids,[]);
  } finally {window.close();}
});

test('existing flagship teams can open their own workshop even before their first branch submission', async () => {
  const slug = 'ustc-nmou';
  const {window,find,form,fields} = setup(slug);
  try {
    await turn();
    assert.equal(find('edit-orchestra').value,slug);
    assert.equal(form.hidden,false);
    assert.equal(fields.city.value,'合肥');
    assert.ok([...find('edit-orchestra').options].some((option) => option.value === 'npu-folk-orchestra'));
  } finally {window.close();}
});

test('profile export preserves sources, published provenance, identity of the team and existing documents', async () => {
  const {window,find,form,change,exported} = setup(npu,undefined,'profile');
  try {
    await turn();
    const profile = find('profile-form');
    const original = read(npu,'profile');
    assert.equal(profile.hidden,false);
    assert.equal(form.hidden,true);
    assert.equal(profile.elements.name.value,original.name);
    const submit = () => profile.dispatchEvent(new window.Event('submit',{cancelable:true}));
    submit();
    assert.deepEqual(await exported('profile'),original);

    profile.elements.summary.value = '面向全校同学的中国器乐合奏课程。';
    profile.elements.sourceLabel.value = '补充来源';
    profile.elements.sourceUrl.value = 'https://www.example.edu/ensemble?sig=temporary';
    submit();
    assert.match(find('workbench-profile-feedback').textContent,/临时授权/);
    assert.equal(find('workbench-profile-download').hasAttribute('href'),false);

    profile.elements.sourceUrl.value = 'https://www.example.edu/ensemble';
    profile.elements.intro.value = '第一段乐团简介。\n \n第二段乐团简介。';
    submit();
    const drafted = await exported('profile');
    assert.equal(drafted.orchestraSlug,npu);
    assert.equal(drafted.credit,original.credit);
    assert.equal(drafted.publicationBasis,original.publicationBasis);
    assert.equal(drafted.state,original.state);
    assert.deepEqual(drafted.intro,['第一段乐团简介。','第二段乐团简介。']);
    assert.deepEqual(drafted.sections,original.sections);
    assert.deepEqual(drafted.aliases,original.aliases);
    assert.deepEqual(drafted.sourceLinks.slice(1),original.sourceLinks);
    assert.deepEqual(drafted.officialLinks,original.officialLinks);
    assert.match(drafted.updatedOn,/^\d{4}-\d{2}-\d{2}$/);
    assert.match(find('workbench-profile-branch').href,new RegExp(`/orchestra/${npu}/`));
    assert.ok(!find('workbench-events-download').hasAttribute('href'));
    change(find('edit-mode'),'events');
    assert.equal(form.hidden,false);
    assert.equal(profile.hidden,true);
    assert.equal(find('workbench-profile-download').hasAttribute('href'),false);
    change(find('edit-existing'),npuEvent.id);
    assert.equal(form.elements.utcOffset.value,'+08:00');
  } finally {window.close();}
});

test('changing the orchestra clears the previous profile file and loads the new team’s draft state', async () => {
  const {window,find,change,exported} = setup(npu,undefined,'profile');
  try {
    const profile = find('profile-form');
    const submit = () => profile.dispatchEvent(new window.Event('submit',{cancelable:true}));
    await turn();
    submit();
    assert.equal((await exported('profile')).orchestraSlug,npu);
    change(find('edit-orchestra'),'ustc-nmou');
    assert.equal(find('workbench-profile-download').hasAttribute('href'),false);
    await turn();
    assert.equal(profile.elements.city.value,'合肥');
    assert.equal(profile.elements.ready.checked,false);
    profile.elements.ready.checked = true;
    submit();
    assert.equal((await exported('profile')).state,'ready');
    assert.equal((await exported('profile')).orchestraSlug,'ustc-nmou');
  } finally {window.close();}
});
