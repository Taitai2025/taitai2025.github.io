/* Generate crawler-readable HTML from the same content used by the live site.
   Run after updating resume, research or notes: node scripts/build-static.cjs */
const fs = require('node:fs');
const path = require('node:path');
const crypto = require('node:crypto');
const { JSDOM } = require('jsdom');
const root = path.resolve(__dirname, '..');
const origin = 'https://taitai2025.github.io';
const read = relative => fs.readFileSync(path.join(root, relative), 'utf8');
const assetVersion = relative => crypto.createHash('sha256').update(fs.readFileSync(path.join(root,relative))).digest('hex').slice(0,12);
// Refresh the active adaptation stylesheet and top-level scripts/styles when
// their content changes, while retaining cacheability for unchanged assets.
const styleEntry='assets/stardust/style/stardust.css';
const adaptationVersion=assetVersion('assets/stardust/style/adaptation.css');
fs.writeFileSync(path.join(root,styleEntry),read(styleEntry).replace(/adaptation\.css(?:\?v=[^'"\)]+)?/,'adaptation.css?v='+adaptationVersion));
const dom = new JSDOM('<div id="mount-resume"></div><div id="mount-research"></div><div id="mount-meditations"></div>', {url:origin+'/',runScripts:'outside-only'});
const w = dom.window;
const sitemapNamespace = 'http://www.sitemaps.org/schemas/sitemap/0.9';
const sitemapPath = path.join(root, 'sitemap.xml');
const existed = fs.existsSync(sitemapPath);
const parser = new w.DOMParser();
const sitemap = parser.parseFromString(existed ? read('sitemap.xml') :
  `<urlset xmlns="${sitemapNamespace}"/>`, 'application/xml');
if (sitemap.documentElement.localName !== 'urlset' || sitemap.documentElement.namespaceURI !== sitemapNamespace) {
  throw new Error('Invalid root sitemap');
}
const entries = document => [...document.getElementsByTagNameNS(sitemapNamespace, 'url')];
const locationOf = entry => entry.getElementsByTagNameNS(sitemapNamespace, 'loc')[0]?.textContent;
const knownUrls = new Map(entries(sitemap).map(entry => [locationOf(entry), entry]));
const today = new Date().toISOString().slice(0, 10);
const normalizedLines = text => text.replace(/\r\n/g, '\n');
let sitemapChanged = !existed;

// Profile builds can run on their own. Retain the score catalogue's sitemap
// entries, and restore any that are missing from the existing root sitemap.
if (fs.existsSync(path.join(root, 'scores/sitemap.xml'))) {
  const scoreMap = parser.parseFromString(read('scores/sitemap.xml'), 'application/xml');
  if (scoreMap.documentElement.localName !== 'urlset' || scoreMap.documentElement.namespaceURI !== sitemapNamespace) {
    throw new Error('Invalid score sitemap');
  }
  for (const entry of entries(scoreMap)) {
    const location = locationOf(entry);
    if (!location || knownUrls.has(location)) continue;
    const imported = sitemap.importNode(entry, true);
    sitemap.documentElement.append('\n  ', imported);
    knownUrls.set(location, imported);
    sitemapChanged = true;
  }
}
for (const file of ['Content/EN/resume_EN.js','Content/ZH/resume_ZH.js','Content/EN/meditations_EN.js','Content/ZH/meditations_ZH.js','Content/research.js','Functions/Research.js']) w.eval(read('assets/js/'+file));
w.document.getElementById('resume').innerHTML = w.RESUME_ZH_INNER_HTML;
w.document.getElementById('meditations').innerHTML = w.MEDITATIONS_ZH_INNER_HTML;
w.Research.render('zh');
let html = read('index.html');
html=html.replace(/((?:src|href)=")((?:\.\/)?assets\/[^"?]+\.(?:js|css))(?:\?v=[^"\s]+)?(")/g,(_,prefix,file,suffix)=>prefix+file+'?v='+assetVersion(file)+suffix);
for (const name of ['resume','research','meditations']) {
  const opening = '<!-- static:'+name+':start -->';
  const closing = '<!-- static:'+name+':end -->';
  const mount = w.document.getElementById('mount-'+name);
  const content = opening+'\n'+mount.outerHTML+'\n'+closing;
  const pattern = new RegExp(opening+'[\\s\\S]*?'+closing);
  html = pattern.test(html) ? html.replace(pattern,()=>content) : html.replace('<div id="mount-'+name+'"></div>',content);
}
const description = '杨书泰（Shutai Yang）的个人主页：中国科学院大学计算数学直博生，培养单位中国科学院数学与系统科学研究院，导师袁亚湘院士。数值优化与谱梯度方法的论文、报告，以及民族音乐、笙演奏和乐团建设经历。';
const pages = [
  {dir:'',section:'cover',title:'杨书泰 Shutai Yang｜个人主页 · 计算数学与民族音乐',description},
  {dir:'about',section:'resume',title:'杨书泰 Shutai Yang｜个人简介、教育经历与荣誉',description},
  {dir:'research',section:'research',title:'杨书泰 Shutai Yang｜科研论文、预印本与学术报告',description:'杨书泰（Shutai Yang）的科研与写作：在袁亚湘院士指导下研究数值优化、Barzilai–Borwein 方法、加权 LMSD、收敛理论与最紧渐近速率。提供论文、arXiv 链接与报告 PDF。'},
  {dir:'notes',section:'meditations',title:'杨书泰 Shutai Yang｜随记、数学与音乐随笔',description:'杨书泰（Shutai Yang）的随记，记录数学学习、民族音乐、笙演奏、学生乐团建设与美育实践。'}
];
const person = {'@type':'Person','@id':origin+'/#person',name:'杨书泰',alternateName:['Shutai Yang','泰泰','Taitai','Thomas'],url:origin+'/about/',image:origin+'/assets/images/profile.jpg',jobTitle:'计算数学专业直博研究生',affiliation:[{'@type':'Organization',name:'中国科学院数学与系统科学研究院',url:'https://www.amss.ac.cn/'},{'@type':'CollegeOrUniversity',name:'中国科学院大学',url:'https://www.ucas.ac.cn/'}],alumniOf:{'@type':'CollegeOrUniversity',name:'中国科学技术大学'},sameAs:['https://orcid.org/0009-0003-5581-2970','https://github.com/Taitai2025'],knowsAbout:['Numerical optimization','Spectral gradient methods','Convergence theory','Sheng','Chinese orchestral music']};
for (const page of pages) {
  const canonical = origin+'/'+(page.dir?page.dir+'/':'');
  let output=html.replace(/<title>[\s\S]*?<\/title>/,'<title>'+page.title+'</title>')
    .replace(/<meta name="description"[^>]*>/,'<meta name="description" content="'+page.description+'">')
    .replace(/<meta name="keywords"[^>]*>\s*/,'')
    .replace(/<link rel="canonical"[^>]*>/,'<link rel="canonical" href="'+canonical+'">')
    .replace(/<meta property="og:title"[^>]*>/,'<meta property="og:title" content="'+page.title+'">')
    .replace(/<meta property="og:description"[^>]*>/,'<meta property="og:description" content="'+page.description+'">')
    .replace(/<meta property="og:url"[^>]*>/,'<meta property="og:url" content="'+canonical+'">')
    .replace(/<base[^>]*>\s*/,'')
    .replace(/<meta name="robots"[^>]*>\s*/,'')
    .replace(/<script id="site-structured-data"[\s\S]*?<\/script>\s*/,'')
    .replace(/<body[^>]*>/,'<body data-lang="zh" data-initial-page="'+page.section+'">');
  // Give each dedicated URL its own crawlable content; runtime mounts the other
  // sections as usual when the visitor navigates without reloading the page.
  if (page.dir) {
    for (const name of ['resume','research','meditations']) {
      if (name === page.section) continue;
      const start = '<!-- static:'+name+':start -->';
      const end = '<!-- static:'+name+':end -->';
      output = output.replace(new RegExp(start+'[\\s\\S]*?'+end),start+'\n<div id="mount-'+name+'"></div>\n'+end);
    }
  }
  const schema={'@context':'https://schema.org','@graph':[person,{'@type':page.section==='resume'||page.section==='cover'?'ProfilePage':'CollectionPage','@id':canonical+'#webpage',url:canonical,name:page.title,description:page.description,inLanguage:['zh-CN','en'],mainEntity:{'@id':origin+'/#person'},isPartOf:{'@id':origin+'/#website'}},{'@type':'WebSite','@id':origin+'/#website',url:origin+'/',name:'杨书泰 Shutai Yang 个人主页',publisher:{'@id':origin+'/#person'}}]};
  output=output.replace('<meta charset="UTF-8" />','<meta charset="UTF-8" />\n<base href="/">\n<meta name="robots" content="index, follow, max-image-preview:large">\n<script id="site-structured-data" type="application/ld+json">'+JSON.stringify(schema).replace(/</g,'\\u003c')+'</script>');
  const dest = page.dir ? path.join(root, page.dir) : root;
  const item = path.join(dest, 'index.html');
  const rendered = output.replace(/[\t ]+\r?$/gm, '');
  const pageChanged = !fs.existsSync(item) || normalizedLines(fs.readFileSync(item, 'utf8')) !== normalizedLines(rendered);
  if (pageChanged) {
    fs.mkdirSync(dest, {recursive: true});
    fs.writeFileSync(item, rendered);
  }

  let entry = knownUrls.get(canonical);
  if (!entry) {
    entry = sitemap.createElementNS(sitemapNamespace, 'url');
    const loc = sitemap.createElementNS(sitemapNamespace, 'loc');
    loc.textContent = canonical;
    entry.append(loc);
    sitemap.documentElement.append('\n  ', entry);
    sitemapChanged = true;
  }
  if (pageChanged) {
    let date = entry.getElementsByTagNameNS(sitemapNamespace, 'lastmod')[0];
    if (!date) {
      date = sitemap.createElementNS(sitemapNamespace, 'lastmod');
      entry.append(date);
    }
    if (date.textContent !== today) {
      date.textContent = today;
      sitemapChanged = true;
    }
  }
}
if (sitemapChanged) {
  const serialized = new w.XMLSerializer().serializeToString(sitemap);
  fs.writeFileSync(sitemapPath, '<?xml version="1.0" encoding="UTF-8"?>\n' + serialized + '\n');
}
console.log('Generated '+pages.length+' static entry pages from shared content.');
dom.window.close();
