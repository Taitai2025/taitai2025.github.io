import assert from 'node:assert/strict';
import {Blob} from 'node:buffer';
import {readFileSync} from 'node:fs';
import {test} from 'node:test';
import {JSDOM} from 'jsdom';

const root = new URL('../scores/orchestras/', import.meta.url);
const code = readFileSync(new URL('event-workbench.js',root),'utf8');
const html = readFileSync(new URL('workbench/index.html',root),'utf8');
const read = (slug,name) => JSON.parse(readFileSync(new URL(`contributions/${slug}/${name}.json`,root),'utf8'));
const turn = () => new Promise((resolve) => setImmediate(resolve));
const ubc = 'ubc-chinese-music-ensemble';
const ucas = 'ucas-ethnic-orchestra';

function setup(slug = '', delay) {
  const {window} = new JSDOM(html,{url:`https://taitai2025.github.io/scores/orchestras/workbench/?orchestra=${slug}`,runScripts:'outside-only'});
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
    const parsed = url.match(/^\/scores\/orchestras\/contributions\/([a-z-]+)\/(events|media)\.json$/);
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
  const {window,find,fields,change,submit,exported} = setup(ubc);
  try {
    await turn();
    const archive = read(ubc,'events');
    const original = archive.events.find((event) => event.id === `${ubc}-2026-spring`);
    change(find('edit-existing'),original.id);
    assert.equal(fields.utcOffset.value,'-07:00');
    assert.equal(find('workbench-programme-rows').children.length,11);
    fields.sourceLabel.value = '校方補充公告';
    fields.sourceUrl.value = 'https://www.example.edu/updated-event';
    fields.mediaUrl.value = 'https://www.example.edu/programme';
    fields.mediaCaption.value = '新版公开节目单';
    fields.mediaCredit.value = '学校艺术中心';
    fields.mediaKind.value = 'programme';
    submit();
    assert.equal(find('workbench-result').hidden,false);
    assert.equal(find('workbench-branch').href,
      `https://github.com/Taitai2025/taitai2025.github.io/tree/orchestra/${ubc}/scores/orchestras/contributions/${ubc}`);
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
  const {window,find,fields,change,submit,exported} = setup(ucas);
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
  const {window,find,fields,change} = setup(ubc,(slug) => slug === ubc ? first : undefined);
  try {
    change(find('edit-orchestra'),ucas);
    await turn();
    assert.equal(fields.city.value,'北京');
    release();
    await turn();
    assert.equal(fields.city.value,'北京');
    const ids=[...find('edit-existing').options].slice(1).map((option) => option.value);
    assert.ok(ids.length);
    assert.ok(ids.every((id) => id.startsWith(`${ucas}-`)));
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
