(() => {
  const root = document.getElementById('workbench');
  if (!root) return;

  const element = (id) => document.getElementById(id);
  const byOrchestra = element('edit-orchestra');
  const existing = element('edit-existing');
  const form = element('event-form');
  const result = element('workbench-result');
  const works = element('workbench-programme-rows');
  const status = element('workbench-status');
  const feedback = element('workbench-form-feedback');
  const fields = form.elements;
  const drafts = new Map();
  const links = [element('workbench-events-download'), element('workbench-media-download')];
  const privateKeys = new Set(['token','access_token','password','secret','signature','sig','auth','authorization','ticket','key','api_key','x-amz-signature','x-amz-credential','x-goog-signature']);
  const secretPattern = /-----BEGIN (?:RSA |EC |OPENSSH )?PRIVATE KEY-----|\b(?:gh[pousr]_[A-Za-z0-9]{30,}|github_pat_[A-Za-z0-9_]{40,}|Score-[A-Za-z0-9_-]{20,})\b/;
  let loadRequest;

  function require(ok, message) {
    if (!ok) throw new Error(message);
  }

  function inputText(text, name, limit) {
    const value = text.trim();
    require(value, `请填写${name}。`);
    require(value.length <= limit, `${name}过长。`);
    require(!secretPattern.test(value) && !/[\u0000-\u0008\u000b\u000c\u000e-\u001f]/.test(value), `${name}包含疑似凭据或不可见字符。`);
    return value;
  }

  function publicLink(text, name) {
    const value = inputText(text, name, 2000);
    let parsed;
    try { parsed = new URL(value); } catch { throw new Error(`${name}无法识别。`); }
    const host = parsed.hostname.toLowerCase();
    const authority = value.match(/^https:\/\/([^/?#]+)/i)?.[1] ?? '';
    require(parsed.protocol === 'https:' && authority && !/[:@\\]/.test(authority) && !value.includes('\\')
      && host.includes('.') && !/^[\d.]+$/.test(host) && !/\.(local|internal|localhost)\.?$/.test(host), `${name}须使用公开机构的 HTTPS 地址。`);
    require(![...parsed.searchParams.keys()].some((key) => privateKeys.has(key.toLowerCase())), `${name}包含临时授权参数，请填写公开网址。`);
    require(host !== 'mp.weixin.qq.com' || parsed.pathname === '/s' || parsed.pathname.startsWith('/s/'), '公众号来源请填写外部读者可打开的文章地址。');
    return value;
  }

  function hideResult() {
    result.hidden = true;
    for (const link of links) {
      const url = link.getAttribute('href');
      if (url) URL.revokeObjectURL(url);
      link.removeAttribute('href');
    }
  }

  function addWork(song = {}) {
    require(works.children.length < 100, '每场最多填写 100 首曲目。');
    const row = element('workbench-work-row').content.firstElementChild.cloneNode(true);
    for (const input of row.querySelectorAll('[data-song]')) input.value = song[input.dataset.song] ?? '';
    works.append(row);
    return row;
  }

  function showWorks() {
    const listed = fields.programmeStatus.value !== 'not-announced';
    element('workbench-programme').hidden = !listed;
    if (listed && !works.children.length) addWork();
  }

  function fillSelector(archive, id = '') {
    existing.replaceChildren(new Option('新增一场活动', ''));
    for (const event of [...archive.events].sort((a,b) => (b.date ?? '').localeCompare(a.date ?? ''))) {
      existing.add(new Option(`${event.dateLabel} · ${event.title}`, event.id));
    }
    existing.value = id;
  }

  function fillForm(event) {
    form.reset();
    hideResult();
    feedback.textContent = '';
    works.replaceChildren();
    const attributes = ['title','status','city','venue','date','dateLabel','time','utcOffset','description','programmeStatus'];
    if (event) {
      for (const name of attributes) fields[name].value = event[name] ?? '';
      fields.sourceLabel.value = event.sourceLinks[0].label;
      fields.sourceUrl.value = event.sourceLinks[0].url;
      for (const song of event.programme) addWork(song);
    } else {
      fields.city.value = byOrchestra.selectedOptions[0]?.dataset.city ?? '';
    }
    const count = event?.mediaIds.length ?? 0;
    element('workbench-media-note').textContent = count
      ? `本活动已关联 ${count} 项媒体，原记录会随导出一起保留。还可增加原发布方链接。`
      : '可添加已经公开的图片或节目单出处。需上传原文件时，按维护指南把获准展示的文件交到本团分支。';
    element('workbench-media-fields').open = false;
    showWorks();
  }

  async function loadOrchestra() {
    loadRequest?.abort();
    const slug = byOrchestra.value;
    form.hidden = true;
    element('edit-existing-label').hidden = true;
    hideResult();
    status.textContent = '';
    if (!slug) return;
    const controller = new AbortController();
    loadRequest = controller;
    status.textContent = '正在读取本团公开档案…';
    try {
      let archive = drafts.get(slug);
      if (!archive) {
        const load = async (name) => {
          const response = await fetch(`/scores/orchestras/contributions/${encodeURIComponent(slug)}/${name}.json`,
            {cache:'no-store', signal:controller.signal});
          require(response.ok, '暂时无法读取本团档案。请稍后重试，或使用维护指南中的分支入口。');
          const data = await response.json();
          require(data.schemaVersion === 1 && data.orchestraSlug === slug && Array.isArray(data[name]), '档案格式已发生变化，请从本团分支打开最新档案。');
          return data;
        };
        const [events, media] = await Promise.all([load('events'),load('media')]);
        if (controller.signal.aborted) return;
        archive = {events,media};
        drafts.set(slug,archive);
      }
      fillSelector(archive.events);
      fillForm();
      element('edit-existing-label').hidden = false;
      form.hidden = false;
      status.textContent = `已读取 ${archive.events.events.length} 条活动，可以新增或补充。`;
    } catch (error) {
      if (!controller.signal.aborted) status.textContent = error.message;
    }
  }

  function readProgramme() {
    if (fields.programmeStatus.value === 'not-announced') return [];
    const programme = [];
    for (const row of works.children) {
      const value = (name) => row.querySelector(`[data-song="${name}"]`).value.trim();
      if (!['title','composer','note'].some((name) => value(name))) continue;
      const song = {title:inputText(value('title'),'曲目名称',200)};
      if (value('composer')) song.composer = inputText(value('composer'),'作曲或编配',500);
      if (value('note')) song.note = inputText(value('note'),'节目说明',500);
      programme.push(song);
    }
    require(programme.length, '选择已公布节目后，请填写至少一首曲目。');
    return programme;
  }

  function nextId(prefix, entries) {
    let number = 1;
    const known = new Set(entries.map((item) => item.id));
    while (known.has(`${prefix}-${number}`)) number += 1;
    return `${prefix}-${number}`;
  }

  function readEvent(slug, prior, all) {
    const named = (field, label, limit) => inputText(fields[field].value,label,limit);
    const date = fields.date.value || null;
    const time = fields.time.value || null;
    if (date) require(/^\d{4}-\d{2}-\d{2}$/.test(date) && !date.startsWith('0000'),'请填写四位年份的有效日期。');
    const dateLabel = date || named('dateLabel','准确日期或日期范围',240);
    const utc = fields.utcOffset.value.trim();
    if (utc) require(date && time && utc !== '-00:00' && /^[+-](?:(?:0\d|1[0-3]):[0-5]\d|14:00)$/.test(utc),
      '填写当地 UTC 偏移时，也需要有效的日期和时间。格式示例为 +08:00。');

    const url = publicLink(fields.sourceUrl.value,'原始公告链接');
    const oldLinks = prior?.sourceLinks ?? [];
    const linked = oldLinks.find((source) => source.url === url);
    const first = {...linked,label:named('sourceLabel','主要来源名称',200),url};
    const sourceLinks = [first,...oldLinks.filter((source) => source.url !== url)];
    require(sourceLinks.length <= 30, '活动已有 30 条来源，请在本团目录内整理来源后再提交。');
    const programme = readProgramme();
    const event = {id:prior?.id ?? nextId(`${slug}-${date ?? 'undated'}`,all),
      title:named('title','活动名称',240),date,dateLabel,time,city:named('city','举办城市',240),venue:named('venue','演出场地',240),
      status:fields.status.value,description:named('description','活动说明',3000),programmeStatus:fields.programmeStatus.value,
      programme,sourceLinks,mediaIds:[...(prior?.mediaIds ?? [])]};
    if (utc) event.utcOffset = utc;

    const normalized = (record) => [record.title,record.dateLabel,record.time ?? '',record.city,record.venue]
      .map((value) => value.normalize('NFKC').replace(/\s+/g,'').toLowerCase()).join('\n');
    require(!all.some((record) => record.id !== event.id && normalized(record) === normalized(event)),
      '已存在同一时间、场地和名称的活动。请在上方选中该场活动再补充。');
    return event;
  }

  function readMedia(slug,event,items) {
    const raw = [fields.mediaUrl.value,fields.mediaCaption.value,fields.mediaCredit.value];
    if (raw.every((value) => !value.trim())) return items;
    const url = publicLink(raw[0],'媒体原发布链接');
    const caption = inputText(raw[1],'媒体图注或名称',1000);
    const credit = inputText(raw[2],'媒体发布机构或摄影署名',1000);
    require(items.length < 200, '本团媒体目录已有 200 项，请联系维护者整理。');
    require(!items.some((item) => item.kind === fields.mediaKind.value && item.url === url && item.eventIds.includes(event.id)),
      '该活动已关联同一类型和地址的媒体。');
    const id = nextId(`${slug}-media`,items);
    const item = {id,kind:fields.mediaKind.value,url,caption,credit,sourceUrl:url,rights:'原发布方公开链接。',
      publicDisplayApproved:false,eventIds:[event.id]};
    event.mediaIds.push(id);
    return [...items,item];
  }

  function download(link, payload) {
    link.href = URL.createObjectURL(new Blob([`${JSON.stringify(payload,null,2)}\n`],{type:'application/json;charset=utf-8'}));
  }

  byOrchestra.addEventListener('change',loadOrchestra);
  existing.addEventListener('change',() => {
    const archive = drafts.get(byOrchestra.value);
    fillForm(archive.events.events.find((event) => event.id === existing.value));
  });
  fields.programmeStatus.addEventListener('change',showWorks);
  form.addEventListener('input',() => { hideResult(); feedback.textContent = ''; });
  element('add-work').addEventListener('click',() => {
    try {
      addWork().querySelector('input').focus();
      hideResult();
    } catch (error) { feedback.textContent = error.message; }
  });
  works.addEventListener('click',(event) => {
    if (!event.target.matches('[data-remove-work]')) return;
    const row = event.target.closest('.workbench-work');
    const focus = row.nextElementSibling?.querySelector('input') ?? element('add-work');
    row.remove();
    hideResult();
    focus.focus();
  });
  form.addEventListener('submit',(submission) => {
    submission.preventDefault();
    hideResult();
    const slug = byOrchestra.value;
    const archive = drafts.get(slug);
    if (!archive) return;
    feedback.textContent = '';
    try {
      const events = archive.events.events;
      const prior = events.find((event) => event.id === existing.value);
      require(prior || events.length < 100, '本团活动目录已有 100 项，请联系维护者归档。');
      const event = readEvent(slug,prior,events);
      const media = readMedia(slug,event,archive.media.media);
      const updated = {events:{...archive.events,events:prior ? events.map((original) => original === prior ? event : original) : [...events,event]},
        media:{...archive.media,media}};
      require(new TextEncoder().encode(JSON.stringify(updated.events,null,2)).length < 512*1024
        && new TextEncoder().encode(JSON.stringify(updated.media,null,2)).length < 128*1024,'生成的目录超过可提交大小，请联系维护者归档。');
      drafts.set(slug,updated);
      fillSelector(updated.events,event.id);
      fillForm(event);
      element('workbench-result-label').textContent = `${event.title} · ${event.dateLabel} · 共 ${updated.events.events.length} 条本团活动`;
      element('workbench-preview').textContent = JSON.stringify(event,null,2);
      element('workbench-branch').href = `https://github.com/Taitai2025/taitai2025.github.io/tree/orchestra/${encodeURIComponent(slug)}/scores/orchestras/contributions/${encodeURIComponent(slug)}`;
      download(links[0],updated.events);
      download(links[1],updated.media);
      result.hidden = false;
      element('workbench-result-title').focus();
    } catch (error) {
      feedback.textContent = error.message;
    }
  });
  const requested = new URL(location.href).searchParams.get('orchestra');
  if ([...byOrchestra.options].some((option) => option.value === requested)) byOrchestra.value = requested;
  if (byOrchestra.value) loadOrchestra();
})();
