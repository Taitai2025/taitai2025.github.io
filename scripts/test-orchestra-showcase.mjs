// Verify the real, generated showcase: no browser, network or remote writes.
// Run after build-score-site.py (or build-orchestra-showcase.py).
import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
import {createRequire} from 'node:module';
import {createHash} from 'node:crypto';
import {setImmediate as yieldToEventLoop} from 'node:timers/promises';

const require = createRequire(import.meta.url);
const {JSDOM, VirtualConsole} = require('jsdom');
const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const script = fs.readFileSync(path.join(root, 'scores/orchestras/showcase.js'), 'utf8');
const css = fs.readFileSync(path.join(root, 'scores/orchestras/showcase.css'), 'utf8');
const data = JSON.parse(fs.readFileSync(path.join(root, 'scores/orchestras/data.json'), 'utf8'));
const nmou = data.orchestras.find(entry => entry.slug === 'ustc-nmou');
const photoCount = nmou.gallery.length;
const videoCount = nmou.videos.length;
const galleryStatus = (current, total = photoCount) => new RegExp(`^${current} / ${total}(?:\\s|$)`);
const directory = '/scores/orchestras/';
const detail = `${directory}ustc-nmou/`;
const routes = [directory, ...data.orchestras.map(entry => `${directory}${entry.slug}/`)];
const contributionDir = path.join(root, directory, 'contributions');
const newGroups = fs.readdirSync(contributionDir, { withFileTypes: true })
  .filter(entry => entry.isDirectory() && !data.orchestras.some(group => group.slug === entry.name))
  .filter(entry => !data.pilotOnly || data.pilotContributions.includes(entry.name))
  .sort((left, right) => data.pilotOnly
    ? data.pilotContributions.indexOf(left.name) - data.pilotContributions.indexOf(right.name)
    : left.name.localeCompare(right.name))
  .map(entry => JSON.parse(fs.readFileSync(path.join(contributionDir, entry.name, 'profile.json'), 'utf8')))
  .filter(profile => profile.state === 'ready');
const groupSlugs = [...data.orchestras.map(entry => entry.slug), ...newGroups.map(profile => profile.orchestraSlug)];
const entryFor = route => data.orchestras.find(entry => route === `${directory}${entry.slug}/`);
const sleep = ms => new Promise(resolve => setTimeout(resolve, ms));
// Static page inspections never evaluate scripts, so a single inert window
// can parse each complete document without retaining a realm per page.
let staticDom;

function surface(route = directory, {query = '', run = true, reduced = false} = {}) {
  const source = fs.readFileSync(path.join(root, route, 'index.html'), 'utf8');
  const errors = [];
  const console = new VirtualConsole();
  console.on('jsdomError', error => errors.push(error.message));
  // Static assertions need the full document, but not another V8 execution
  // realm. Keep isolated script realms only for the interaction fixtures.
  const url = `https://taitai2025.github.io${route}${query}`;
  let dom;
  if (run) {
    dom = new JSDOM(source, {url, runScripts: 'outside-only', virtualConsole: console});
  } else {
    staticDom ||= new JSDOM('');
    dom = staticDom;
    dom.reconfigure({url});
    dom.window.document.open();
    dom.window.document.write(source);
    dom.window.document.close();
  }
  const w = dom.window;
  const doc = w.document;
  const q = selector => doc.querySelector(selector);
  const all = selector => [...doc.querySelectorAll(selector)];
  const scrolls = [];
  let reduce = reduced;
  let fetches = 0;
  if (run) {
    w.matchMedia = () => ({matches: reduce});
    w.fetch = async () => { fetches += 1; throw new Error('Offline by test design'); };
  }
  const track = q('[data-gallery-track]');
  if (run && track) {
    const slides = all('[data-gallery-slide]');
    track.getBoundingClientRect = () => ({left: 100, right: 1100, width: 1000, top: 0, bottom: 500, height: 500});
    slides.forEach((slide, index) => {
      slide.getBoundingClientRect = () => ({left: 100 + index * 810 - track.scrollLeft, right: 890 + index * 810 - track.scrollLeft, width: 790, top: 0, bottom: 500, height: 500});
    });
    track.scrollTo = options => {
      scrolls.push(options);
      track.scrollLeft = Math.min(slides.length * 790 + (slides.length - 1) * 20 - 1000, options.left);
      track.dispatchEvent(new w.Event('scroll'));
    };
    all('[data-gallery-slide] img').forEach(img => {
      Object.defineProperty(img, 'complete', {configurable: true, value: true});
      Object.defineProperty(img, 'naturalWidth', {configurable: true, value: Number(img.getAttribute('width'))});
    });
  }
  if (run) w.eval(script);
  const type = (selector, value, event = 'input') => {
    const node = q(selector);
    node.value = value;
    node.dispatchEvent(new w.Event(event, {bubbles: true}));
  };
  const key = (node, key, options = {}) => {
    const event = new w.KeyboardEvent('keydown', {key, bubbles: true, cancelable: true, ...options});
    node.dispatchEvent(event);
    return event;
  };
  return {w, doc, q, all, type, key, scrolls, errors, setReduced(value) { reduce = value; }, get fetches() { return fetches; }, async close() {
    if (run) dom.window.close();
    else {
      doc.open();
      doc.write('<!doctype html><html><head></head><body></body></html>');
      doc.close();
    }
    // Drain pending document work before the next complete-page fixture.
    await yieldToEventLoop();
  }};
}

const results = [];
await verifyExactUcasAlias();

async function verifyExactUcasAlias() {
  const surfaceUnderTest=surface();
  try {
    surfaceUnderTest.type('[data-showcase-search]','国科大');
    const matches=surfaceUnderTest.all('.orchestra-directory-card:not([hidden])');
    assert.deepEqual(matches.map(card=>card.querySelector('h3 a').getAttribute('href')),['/scores/orchestras/ucas-ethnic-orchestra/']);
    assert.equal(matches[0].querySelector('.orchestra-number').textContent,'03');
  } finally {await surfaceUnderTest.close();}
}
async function check(name, task) {
  try {
    await task();
    results.push({name, passed: true});
    console.log(`PASS ${name}`);
  } catch (error) {
    const failure = error.stack || error.message;
    results.push({name, passed: false, error: failure});
    console.log(`FAIL ${name}`);
    console.error(failure);
  }
  // Let references in the completed callback leave the active task before
  // constructing the next full-page fixture. Also report progress promptly
  // so an external interruption cannot hide which checks completed.
  await yieldToEventLoop();
}

await check('static pages remain useful without JavaScript or a data fetch', async () => {
  for (const route of routes) {
    const s = surface(route, {run: false});
    try {
      const entry = entryFor(route);
      assert.equal(s.all('h1').length, 1);
      assert.equal(s.all('[data-showcase-entry][hidden]').length, 0);
      if (s.q('[data-showcase-form]')) assert.equal(s.q('[data-showcase-form]').hidden, true);
      if (entry) {
        assert.equal(s.all('[data-gallery-slide]').length, entry.gallery.length);
        assert.equal(s.all('.orchestra-video').length, entry.videos.length);
        assert.ok(s.q('#sources').textContent.trim().length > 20, 'Each orchestra identifies its own source');
        if (route === detail) {
          assert.match(s.q('#story').textContent, /2002 年 12 月/);
          assert.match(s.q('#story').textContent, /中华音韵/);
          assert.match(s.q('#sources').textContent, /“70 余位正式演奏员”和“23 届专场音乐会”是原稿发表时的记录/);
          assert.match(s.q('#sources').textContent, /原文发布日期\s*2026-04-26/);
          assert.doesNotMatch(s.q('.orchestra-detail-hero').textContent, /70\s*余|23\s*届/);
        }
      } else {
        assert.equal(s.all('.orchestra-directory-card').length, groupSlugs.length);
        assert.deepEqual(s.all('.orchestra-directory-card .orchestra-number').map((item) => item.textContent),
            groupSlugs.map((_, index) => String(index + 1).padStart(2, '0')));
        assert.deepEqual(s.all('.orchestra-directory-card h3 a').map((item) => item.getAttribute('href')),
            groupSlugs.map(slug => directory + slug + '/'));
        assert.ok(s.q('.orchestra-collection-note').textContent.includes(`当前收录 ${groupSlugs.length} 支乐团`));
      }
    } finally { await s.close(); }
  }
});

await check('SEO describes real entries and uses real local photographs', async () => {
  for (const route of routes) {
    const s = surface(route, {run: false});
    try {
      const entry = entryFor(route);
      assert.equal(s.q('link[rel=canonical]').href, `https://taitai2025.github.io${route}`);
      assert.ok(s.q('meta[name=description]').content.length >= 30);
      const socialImage = new URL(s.q('meta[property="og:image"]').content);
      assert.equal(socialImage.origin, 'https://taitai2025.github.io');
      assert.ok(fs.existsSync(path.join(root, socialImage.pathname)));
      assert.ok(s.q('meta[property="og:image:alt"]').content.length > 10);
      const schema = JSON.parse(s.q('script[type="application/ld+json"]').textContent);
      const trail = schema['@graph'].find(node => node['@type'] === 'BreadcrumbList');
      const brand = s.q('meta[property="og:site_name"]').content;
      assert.equal(brand, '国乐同台');
      assert.equal(trail.itemListElement[0].name, brand);
      assert.equal(s.q('.orchestra-breadcrumbs a[href="/scores/"]').textContent, brand);
      const page = schema['@graph'].find(node => node['@type'] === 'WebPage');
      if (page) assert.ok(page.name.endsWith('｜' + brand));
      if (entry) {
        const group = schema['@graph'].find(node => node['@type'] === 'MusicGroup');
        assert.equal(group.name, entry.name);
        if (entry.founded) assert.equal(group.foundingDate, entry.founded);
        else assert.equal(group.foundingDate, undefined, 'Unknown founding dates are not invented for search engines');
        const official = Object.entries(entry.sources).filter(([key, value]) => key.startsWith('official') && value?.url).map(([, value]) => value.url);
        assert.deepEqual(group.sameAs || [], official);
        assert.ok(!JSON.stringify(schema).includes('datePublished'));
        assert.ok(!JSON.stringify(schema).includes('numberOfEmployees'));
      } else {
        const collection = schema['@graph'].find(node => node['@type'] === 'CollectionPage');
        assert.equal(collection.mainEntity.numberOfItems, groupSlugs.length);
        assert.deepEqual(collection.mainEntity.itemListElement.map(item => item.url), groupSlugs.map(slug => `https://taitai2025.github.io${directory}${slug}/`));
      }
      for (const img of s.all('img')) {
        const src = img.getAttribute('src') || img.dataset.photoSrc;
        assert.ok(src && img.alt.trim());
        if (img.dataset.photoSrc) {
          assert.equal(img.hasAttribute('src'), false);
          assert.equal(img.closest('[data-photo-frame]').hidden, true);
        }
        if (src.startsWith('/')) {
          assert.ok(Number(img.width) > 0 && Number(img.height) > 0);
          assert.ok(fs.existsSync(path.join(root, src)));
        } else {
          assert.equal(new URL(src).protocol, 'https:');
        }
      }
      for (const [selector, attribute, asset] of [
        ['link[rel=stylesheet]', 'href', '/scores/orchestras/showcase.css'],
        ['script[src]', 'src', '/scores/orchestras/showcase.js'],
      ]) {
        const matches = s.all(selector).filter(node => new URL(node.getAttribute(attribute), s.w.location.href).pathname === asset);
        assert.equal(matches.length, 1, `One current ${asset} reference`);
        const url = new URL(matches[0].getAttribute(attribute), s.w.location.href);
        const fingerprint = createHash('sha256').update(fs.readFileSync(path.join(root, asset))).digest('hex').slice(0, 12);
        assert.equal(url.searchParams.get('v'), fingerprint, `Cache fingerprint for ${asset}`);
      }
    } finally { await s.close(); }
  }
});

await check('every source, internal jump and downloaded intake template resolves', async () => {
  for (const route of routes) {
    const s = surface(route, {run: false});
    try {
      const ids = s.all('[id]').map(node => node.id);
      assert.equal(new Set(ids).size, ids.length);
      for (const a of s.all('.orchestra-showcase a[href]')) {
        const href = a.getAttribute('href');
        if (href.startsWith('#')) assert.ok(s.doc.getElementById(href.slice(1)), `Missing jump ${href}`);
        else if (href.startsWith('/')) {
          const url = new URL(href, s.w.location.href);
          const target = path.join(root, url.pathname, url.pathname.endsWith('/') ? 'index.html' : '');
          assert.ok(fs.existsSync(target), `Missing local file ${target}`);
          if (url.hash && url.pathname.endsWith('.pdf')) {
            assert.match(url.hash, /^#page=[1-9][0-9]*$/, 'PDF source link keeps a page selector');
            assert.equal(fs.readFileSync(target).subarray(0, 5).toString(), '%PDF-', 'Source page targets an actual PDF');
          } else if (url.hash) assert.ok(fs.readFileSync(target, 'utf8').includes(`id="${url.hash.slice(1)}"`), `Missing source anchor ${url.href}`);
        } else if (href.startsWith('mailto:')) {
          assert.equal(new URL(href).pathname, 'yangshutai26@mails.ucas.ac.cn');
          assert.ok(new URL(href).searchParams.get('subject'), 'Submission email has a useful subject');
        } else {
          assert.ok(href.startsWith('https://'));
          if (a.target === '_blank') assert.ok(a.rel.includes('noopener') && a.rel.includes('noreferrer'));
        }
      }
      const intake = s.q('a[download]');
      assert.ok(intake.href.endsWith('/scores/orchestras/intake-template.txt'));
      assert.ok(s.q('#contribute a[href="/scores/orchestras/submit/"]'), 'The orchestra call to action opens its dedicated intake');
      assert.equal(s.q('#contribute a[href="/scores/tools/cooperation/#cooperation"]'), null);
      assert.match(s.q('#contribute').textContent, /填好模板后，可将介绍和照片发至/);
      assert.ok(s.q('#contribute a[href^="mailto:"]'));
    } finally { await s.close(); }
  }
});

await check('Chinese aliases, case and fullwidth multi-word searches match the real orchestra', async () => {
  const s = surface();
  try {
    for (const value of ['中科大', '中国科大', '小乐', '合肥', 'ＮＭＯＵ USTC', 'nationalities music']) {
      s.type('[data-showcase-search]', value);
      assert.equal(s.all('[data-showcase-entry]:not([hidden])').length, 1, value);
    }
    assert.equal(s.fetches, 0);
    assert.deepEqual(s.errors, []);
  } finally { await s.close(); }
});

await check('empty results explain the next step; reset restores results and focuses the search', async () => {
  const s = surface(directory, {query: '?from=homepage#orchestra-list'});
  try {
    s.type('[data-showcase-search]', '尚未收录的另一所学校');
    assert.equal(s.all('[data-showcase-entry]:not([hidden])').length, 0);
    assert.equal(s.q('[data-showcase-empty]').hidden, false);
    assert.ok(s.q('[data-showcase-status]').textContent.includes(`0 / ${groupSlugs.length}`));
    assert.equal(new URL(s.w.location.href).searchParams.get('from'), 'homepage');
    assert.equal(s.w.location.hash, '#orchestra-list');
    s.q('[data-showcase-reset]').click();
    assert.equal(s.all('[data-showcase-entry]:not([hidden])').length, groupSlugs.length);
    assert.equal(s.q('[data-showcase-empty]').hidden, true);
    assert.equal(s.doc.activeElement, s.q('[data-showcase-search]'));
    assert.equal(new URL(s.w.location.href).searchParams.get('q'), null);
  } finally { await s.close(); }
});

await check('public-source entries are discoverable and link to the original programmes and photographs', async () => {
  const s = surface();
  try {
    for (const profile of newGroups.filter(group => group.publicationBasis === 'public-source')) {
      const route = `${directory}${profile.orchestraSlug}/`;
      const expected = s.all('[data-showcase-entry]').find(card => card.querySelector(`h3 a[href="${route}"]`));
      assert.ok(expected, `Missing directory card for ${profile.orchestraSlug}`);
      const label = profile.aliases?.[0] || profile.name;
      s.type('[data-showcase-search]', label);
      assert.equal(expected.hidden,false,label);
      const page = surface(route,{run:false});
      try {
        assert.equal(page.q('link[rel=canonical]').href,`https://taitai2025.github.io${route}`);
        assert.equal(page.q('#member-contribution h2').textContent,'乐团故事');
        assert.ok(page.q('#sources .contribution-sources a[href^="https://"]'));
        assert.ok(page.q('.orchestra-jump a[href="#sources"]'));
        const imageLink = expected.querySelector('a.orchestra-card-image');
        const cover = imageLink?.querySelector('img');
        if (cover) {
          assert.equal(imageLink.getAttribute('href'),route);
          assert.ok(imageLink.querySelector('.orchestra-image-label').textContent.trim());
          const hero = page.q('.orchestra-detail-hero .orchestra-hero-photo img');
          assert.equal(hero.getAttribute('src'),cover.getAttribute('src'));
          assert.ok(hero.alt.trim());
        }
        for (const media of page.all('#performances figure img')) {
          assert.ok(media.alt.trim());
        }
      } finally { await page.close(); }
    }
  } finally { await s.close(); }
});

await check('contributed detail pages describe their orchestra and cover with canonical entity ids', async () => {
  for (const profile of newGroups) {
    const page = surface(directory + profile.orchestraSlug + '/', {run: false});
    try {
      const schema = JSON.parse(page.q('script[type="application/ld+json"]').textContent);
      const entity = schema['@graph'].find(node => node['@type'] === 'MusicGroup');
      const webPage = schema['@graph'].find(node => node['@type'] === 'WebPage');
      assert.equal(entity.name, profile.name);
      assert.equal(entity.url, page.q('link[rel=canonical]').href);
      assert.equal(entity['@id'], entity.url + '#orchestra');
      assert.equal(webPage.mainEntity['@id'], entity['@id']);
      assert.deepEqual(entity.alternateName || [], profile.aliases || []);
      assert.equal(entity.memberOf.name, profile.university);
      assert.equal(entity.image, webPage.primaryImageOfPage?.contentUrl);
      assert.equal(entity.sameAs, undefined, 'Contribution links may describe events or institutions');
      const media = JSON.parse(fs.readFileSync(path.join(contributionDir, profile.orchestraSlug, 'media.json'), 'utf8')).media;
      for (const image of page.all('#performances figure img')) {
        const href = image.getAttribute('src');
        const record = media.find(item => item.url === href || href === directory + 'contributions/' + profile.orchestraSlug + '/' + item.url);
        assert.ok(record, href);
        if (Number.isInteger(record.width) && Number.isInteger(record.height)) {
          assert.equal(image.width, record.width);
          assert.equal(image.height, record.height);
        }
        assert.ok(image.alt.trim());
        assert.equal(image.parentElement.getAttribute('href'), href);
      }
    } finally { await page.close(); }
  }
});

await check('shareable search URLs and back navigation restore filters without HTML injection', async () => {
  const s = surface(directory, {query: '?q=NMOU&country=CN'});
  try {
    assert.equal(s.q('[data-showcase-search]').value, 'NMOU');
    assert.equal(s.q('[data-showcase-select]').value, 'CN');
    const originalImages = s.all('img').length;
    s.type('[data-showcase-search]', '<img src=x onerror=alert(1)>');
    assert.equal(s.all('img').length, originalImages);
    assert.equal(s.all('[data-showcase-entry]:not([hidden])').length, 0);
    s.w.history.pushState({}, '', '?q=合肥&country=CN');
    s.w.dispatchEvent(new s.w.PopStateEvent('popstate'));
    assert.equal(s.q('[data-showcase-search]').value, '合肥');
    assert.equal(s.all('[data-showcase-entry]:not([hidden])').length, 1);
    s.w.history.pushState({}, '', '?country=unregistered');
    s.w.dispatchEvent(new s.w.PopStateEvent('popstate'));
    assert.equal(s.q('[data-showcase-select]').value, '');
    const submit = new s.w.Event('submit', {bubbles: true, cancelable: true});
    s.q('[data-showcase-form]').dispatchEvent(submit);
    assert.ok(submit.defaultPrevented);
  } finally { await s.close(); }
});

await check('performance title and year filters compose and retain the full static archive', async () => {
  const s = surface(detail, {query: '?year=2025'});
  try {
    assert.equal(s.all('.orchestra-video:not([hidden])').length, nmou.videos.filter(video => video.year === 2025).length);
    s.type('[data-showcase-select]', '2021', 'change');
    s.type('[data-showcase-search]', 'acg');
    assert.equal(s.all('.orchestra-video:not([hidden])').length, 1);
    assert.match(s.q('.orchestra-video:not([hidden])').textContent, /2021.*ACG/s);
    s.type('[data-showcase-select]', '2025', 'change');
    assert.equal(s.all('.orchestra-video:not([hidden])').length, 0);
    assert.equal(s.q('[data-showcase-empty]').hidden, false);
    s.q('[data-showcase-form]').reset();
    assert.equal(s.all('.orchestra-video:not([hidden])').length, videoCount);
    assert.equal(s.q('[data-showcase-empty]').hidden, true);
    assert.equal(s.fetches, 0);
  } finally { await s.close(); }
});

await check('every listed orchestra opens its own static detail, gallery and performance filters', async () => {
  const listing = surface(directory);
  try {
    for (const entry of data.orchestras) {
      listing.type('[data-showcase-search]', entry.name);
      const visible = listing.all('[data-showcase-entry]:not([hidden])');
      assert.equal(visible.length, 1, entry.slug);
      assert.equal(visible[0].querySelector('h3 a').getAttribute('href'), `${directory}${entry.slug}/`);
      const s = surface(`${directory}${entry.slug}/`);
      try {
        const photos = entry.gallery.length;
        assert.equal(s.all('[data-gallery-slide]').length, photos);
        assert.equal(s.all('[data-gallery-to]').length, photos);
        assert.match(s.q('[data-gallery-status]').textContent, galleryStatus(1, photos));
        s.q(`[data-gallery-to="${photos - 1}"]`).click();
        await sleep(160);
        assert.match(s.q('[data-gallery-status]').textContent, galleryStatus(photos, photos));
        assert.equal(s.q('[data-gallery-next]').disabled, true);
        const years = [...new Set(entry.videos.map(video => video.year))];
        for (const year of years) {
          s.type('[data-showcase-select]', String(year), 'change');
          assert.equal(s.all('.orchestra-video:not([hidden])').length, entry.videos.filter(video => video.year === year).length, `${entry.slug} ${year}`);
        }
        s.q('[data-showcase-form]').reset();
        assert.equal(s.all('.orchestra-video:not([hidden])').length, entry.videos.length);
        assert.deepEqual(s.errors, []);
        assert.equal(s.fetches, 0);
      } finally { await s.close(); }
    }
    listing.q('[data-showcase-reset]').click();
    assert.equal(listing.all('[data-showcase-entry]:not([hidden])').length, groupSlugs.length);
  } finally { await listing.close(); }
});

await check('NPU submission keeps its provenance, uncertain founding date and event-label years separate from NMOU facts', async () => {
  const entry = data.orchestras.find(orchestra => orchestra.slug === 'npu-folk-orchestra');
  assert.ok(entry, 'The user-supplied NPU orchestra is included');
  const s = surface(`${directory}${entry.slug}/`, {run: false});
  try {
    assert.ok(s.q('h1').textContent.replace(/\s+/g, '').includes(entry.name));
    assert.equal(s.all('.orchestra-voices li').length, 4);
    assert.doesNotMatch(s.q('#story').textContent, /2002 年 12 月|中华音韵|中国科学技术大学/);
    const note = s.q('.orchestra-source-note').textContent;
    assert.match(note, /2005/);
    assert.match(note, /口述/);
    assert.match(note, /2005年成立说法为口述.*尚缺可核对的团史依据/);
    assert.match(note, /2026 年 11 月/);
    assert.match(note, /可在本站的乐团介绍中展示.*转载.*联系资料提供者/);
    const graph = JSON.parse(s.q('script[type="application/ld+json"]').textContent)['@graph'];
    const group = graph.find(item => item['@type'] === 'MusicGroup');
    assert.equal(group.foundingDate, undefined);
    assert.equal(group.sameAs, undefined);
    assert.equal(s.q('a[href="https://space.bilibili.com/64643274"]'), null, 'NPU must not inherit NMOU official-account links');
    assert.equal(s.all('.orchestra-honor').length, 0, 'Participation must not become an unverified award');
    const performances = s.q('#performances');
    assert.match(performances.textContent, /2026 新年音乐会的演出节选.*2025 年 12 月 25 日/);
    assert.match(performances.textContent, /2025\.12\.25/);
    assert.match(performances.textContent, /视频链接由乐队供稿/);
    for (const card of s.all('.orchestra-video')) {
      const url = new URL(card.querySelector('h3 a').href);
      assert.equal(url.search, '');
    }
    for (const link of s.all('a[href]')) assert.doesNotMatch(link.getAttribute('href'), /\.docx?(?:$|\?)/i, 'The original editable submission is not a public download');
  } finally { await s.close(); }
});

await check('keyboard focus cancels an automatic photo transfer during decode or dissolve', async () => {
  const source = surface(directory + 'hzau-xinxian-orchestra/', {run: false});
  const markup = source.q('[data-photo-story]').outerHTML;
  await source.close();
  const review = new JSDOM(markup, {runScripts: 'outside-only'});
  const w = review.window;
  const story = w.document.querySelector('[data-photo-story]');
  const frames = [...story.querySelectorAll('[data-photo-frame]')];
  const currentLink = frames[0].querySelector('a');
  const toggle = story.querySelector('[data-photo-toggle]');
  const next = story.querySelector('[data-photo-next]');
  const timers = new Map();
  let timerId = 0;
  w.setTimeout = (callback, delay) => { timers.set(++timerId, {callback, delay}); return timerId; };
  w.clearTimeout = id => timers.delete(id);
  w.matchMedia = () => ({matches: false});
  Object.defineProperty(w.document, 'hidden', {value: false});
  const image = frames[1].querySelector('img');
  Object.defineProperty(image, 'naturalWidth', {value: 700});
  let decode;
  image.decode = () => new Promise(resolve => { decode = resolve; });
  function fire(delay) {
    const job = [...timers].find(([, value]) => value.delay === delay);
    assert.ok(job, 'Missing expected timer ' + delay);
    timers.delete(job[0]);
    job[1].callback();
  }
  function assertFirstPhotoFocused() {
    assert.equal(story.dataset.photoPlayback, 'paused');
    assert.equal(w.document.activeElement, currentLink);
    assert.equal(frames[0].getAttribute('aria-hidden'), 'false');
    assert.equal(frames[0].hasAttribute('inert'), false);
    assert.equal(frames[1].classList.contains('is-entering'), false);
    assert.equal(story.querySelector('[data-photo-count]').textContent, '1 / ' + frames.length);
  }
  try {
    w.eval(script);
    const interval = Number(story.dataset.photoInterval);
    assert.equal(image.hasAttribute('src'), false);
    assert.equal(frames[2].querySelector('img').hasAttribute('src'), false);
    fire(interval);
    assert.equal(image.getAttribute('src'), image.dataset.photoSrc);
    assert.equal(frames[2].querySelector('img').hasAttribute('src'), false);
    currentLink.focus();
    decode();
    await yieldToEventLoop();
    assertFirstPhotoFocused();

    toggle.focus();
    toggle.click();
    fire(interval);
    decode();
    await yieldToEventLoop();
    assert.ok(frames[1].classList.contains('is-entering'));
    currentLink.focus();
    assertFirstPhotoFocused();
    assert.ok(![...timers.values()].some(({delay}) => delay === 1850));

    next.focus();
    next.click();
    decode();
    await yieldToEventLoop();
    fire(1850);
    assert.equal(story.querySelector('[data-photo-count]').textContent, '2 / ' + frames.length);
    assert.equal(story.dataset.photoPlayback, 'paused');
    assert.equal(w.document.activeElement, next);
  } finally { review.window.close(); }
});

await check('gallery controls stop at either boundary and reveal the selected photo number', async () => {
  const s = surface(detail);
  try {
    assert.equal(s.q('[data-gallery-controls]').hidden, false);
    assert.equal(s.q('[data-gallery-prev]').disabled, true);
    assert.equal(s.q('[data-gallery-next]').disabled, false);
    assert.equal(s.scrolls.length, 0, 'The gallery must not auto-play');
    s.q('[data-gallery-next]').click();
    assert.equal(s.scrolls.at(-1).left, 810);
    assert.match(s.q('[data-gallery-status]').textContent, galleryStatus(2));
    assert.equal(s.q('[data-gallery-to="1"]').getAttribute('aria-current'), 'true');
    s.q(`[data-gallery-to="${photoCount - 1}"]`).click();
    await sleep(160);
    assert.match(s.q('[data-gallery-status]').textContent, galleryStatus(photoCount));
    assert.equal(s.q('[data-gallery-next]').disabled, true);
    s.q('[data-gallery-to="0"]').click();
    assert.equal(s.q('[data-gallery-prev]').disabled, true);
    assert.equal(s.all('[data-gallery-to][aria-current=true]').length, 1);
    assert.deepEqual(s.errors, []);
  } finally { await s.close(); }
});

await check('keyboard navigation works on the gallery without stealing keys from image links', async () => {
  const s = surface(detail);
  try {
    const track = s.q('[data-gallery-track]');
    track.focus();
    assert.equal(track.tabIndex, 0);
    assert.ok(s.key(track, 'ArrowRight').defaultPrevented);
    assert.match(s.q('[data-gallery-status]').textContent, galleryStatus(2));
    assert.ok(s.key(track, 'End').defaultPrevented);
    assert.match(s.q('[data-gallery-status]').textContent, galleryStatus(photoCount));
    s.key(track, 'Home');
    assert.match(s.q('[data-gallery-status]').textContent, galleryStatus(1));
    const before = s.scrolls.length;
    assert.equal(s.key(s.q('.orchestra-gallery-image'), 'ArrowRight').defaultPrevented, false);
    assert.equal(s.key(track, 'ArrowRight', {ctrlKey: true}).defaultPrevented, false);
    assert.equal(s.scrolls.length, before);
  } finally { await s.close(); }
});

await check('touch or scrollbar movement updates controls after scrolling stops', async () => {
  const s = surface(detail);
  try {
    const track = s.q('[data-gallery-track]');
    track.scrollLeft = 2430;
    track.dispatchEvent(new s.w.Event('scroll'));
    await sleep(160);
    assert.match(s.q('[data-gallery-status]').textContent, galleryStatus(4));
    assert.equal(s.q('[data-gallery-to="3"]').getAttribute('aria-current'), 'true');
    assert.equal(s.q('[data-gallery-prev]').disabled, false);
  } finally { await s.close(); }
});

await check('reduced motion is honoured when the preference changes during the visit', async () => {
  const s = surface(detail);
  try {
    s.q('[data-gallery-next]').click();
    assert.equal(s.scrolls.at(-1).behavior, 'smooth');
    s.setReduced(true);
    s.q('[data-gallery-next]').click();
    assert.equal(s.scrolls.at(-1).behavior, 'auto');
    assert.match(css, /@media\(prefers-reduced-motion:reduce\)/);
  } finally { await s.close(); }
});

await check('failed images retain their captions and explain the failure without hiding the archive', async () => {
  const s = surface(detail);
  try {
    const slide = s.q('[data-gallery-slide]');
    const img = slide.querySelector('img');
    const caption = slide.querySelector('h3').textContent;
    assert.ok(caption.trim());
    img.dispatchEvent(new s.w.Event('error'));
    assert.equal(slide.querySelector('[data-image-error]').hidden, false);
    assert.ok(img.classList.contains('is-unavailable'));
    assert.equal(slide.querySelector('h3').textContent, caption);
    assert.equal(s.all('.orchestra-video:not([hidden])').length, videoCount);
    img.dispatchEvent(new s.w.Event('load'));
    assert.equal(slide.querySelector('[data-image-error]').hidden, true);
    assert.equal(s.fetches, 0);
    assert.deepEqual(s.errors, []);
  } finally { await s.close(); }
});

await check('print stylesheet expands the complete photo gallery and filtered performance archive', () => {
  const print = css.slice(css.indexOf('@media print'));
  assert.match(print, /\.orchestra-gallery-track\{[^}]*display:grid[^}]*overflow:visible/);
  assert.match(print, /\[data-showcase-entry\]\[hidden\]\{display:block!important/);
  assert.match(print, /\.orchestra-gallery-slide\{[^}]*break-inside:avoid/);
  assert.match(print, /content:attr\(href\)/);
});

console.log(`${results.filter(result => result.passed).length}/${results.length} showcase checks passed.`);
if (results.some(result => !result.passed)) process.exitCode = 1;
staticDom?.window.close();
await yieldToEventLoop();
