(() => {
  const root = document.getElementById('workbench');
  if (!root) return;

  const element = (id) => document.getElementById(id);
  const byOrchestra = element('edit-orchestra');
  const mode = element('edit-mode');
  const existing = element('edit-existing');
  const form = element('event-form');
  const profileForm = element('profile-form');
  const result = element('workbench-result');
  const profileResult = element('workbench-profile-result');
  const works = element('workbench-programme-rows');
  const status = element('workbench-status');
  const feedback = element('workbench-form-feedback');
  const profileFeedback = element('workbench-profile-feedback');
  const fields = form.elements;
  const drafts = new Map();
  const links = [element('workbench-events-download'), element('workbench-media-download')];
  const profileDownload = element('workbench-profile-download');
  const identityFields = {name:'乐团全称',university:'所属高校',country:'国家或地区',city:'所在城市',credit:'资料署名'};
  const privateKeys = new Set(['token','access_token','password','secret','signature','sig','auth','authorization','ticket','key','api_key','x-amz-signature','x-amz-credential','x-goog-signature']);
  const secretPattern = /-----BEGIN (?:RSA |EC |OPENSSH )?PRIVATE KEY-----|\b(?:gh[pousr]_[A-Za-z0-9]{30,}|github_pat_[A-Za-z0-9_]{40,}|Score-[A-Za-z0-9_-]{20,})\b/;
  let loadRequest;
  const sourceNote = document.createElement('p');
  sourceNote.id = 'workbench-source-note';
  sourceNote.className = 'workbench-hint';
  sourceNote.hidden = true;
  fields.sourceUrl.closest('.workbench-fields').after(sourceNote);
  for (const field of [fields.sourceLabel, fields.sourceUrl]) field.setAttribute('aria-describedby', sourceNote.id);

  function canRetainSource(prior) {
    return Boolean(prior?.status === 'completed' && prior.sourceNote && fields.status.value === 'completed');
  }

  function updateSourceRequirements() {
    const prior = drafts.get(byOrchestra.value)?.events.events.find(event => event.id === existing.value);
    const retained = canRetainSource(prior);
    fields.sourceLabel.required = !retained || Boolean(fields.sourceUrl.value.trim());
    fields.sourceUrl.required = !retained || Boolean(fields.sourceLabel.value.trim());
    for (const [field, label] of [[fields.sourceLabel, '主要来源名称'], [fields.sourceUrl, '原始公告 HTTPS 链接']]) {
      field.closest('label').querySelector('span').textContent = label + (field.required ? '（必填）' : '（可选补充）');
    }
    sourceNote.hidden = !prior?.sourceNote;
    sourceNote.textContent = prior?.sourceNote
      ? `已保留原记录出处：${prior.sourceNote}` + (retained ? ' 可保留原依据整理投稿；补充公开公告时，请同时填写名称和链接。' : ' 当前状态需要提供公开公告。')
      : '';
  }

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

  function hideResult(panel = result, downloads = links) {
    panel.hidden = true;
    for (const link of downloads) {
      const url = link.getAttribute('href');
      if (url) URL.revokeObjectURL(url);
      link.removeAttribute('href');
    }
  }

  function fillProfile(profile) {
    const values = profileForm.elements;
    profileForm.reset();
    hideResult(profileResult,[profileDownload]);
    profileFeedback.textContent = '';
    for (const name of [...Object.keys(identityFields),'summary']) values[name].value = profile[name];
    values.intro.value = profile.intro.join('\n\n');
    values.sections.value = profile.sections.join('\n');
    values.aliases.value = (profile.aliases ?? []).join('\n');
    values.ready.checked = profile.state === 'ready';
    for (const [prefix,records] of [['source',profile.sourceLinks],['official',profile.officialLinks]]) {
      values[`${prefix}Label`].value = records[0]?.label ?? '';
      values[`${prefix}Url`].value = records[0]?.url ?? '';
    }
    element('workbench-profile-sources').textContent = `已保存 ${profile.sourceLinks.length} 条资料来源和 ${profile.officialLinks.length} 个官方入口。填入新地址会保留原记录。`;
  }

  function showMode() {
    const archive = drafts.get(byOrchestra.value);
    const profile = mode.value === 'profile';
    form.hidden = profile || !archive;
    profileForm.hidden = !profile || !archive;
    element('edit-existing-label').hidden = form.hidden;
    hideResult();
    hideResult(profileResult,[profileDownload]);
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
      fields.sourceLabel.value = event.sourceLinks[0]?.label ?? '';
      fields.sourceUrl.value = event.sourceLinks[0]?.url ?? '';
      for (const song of event.programme) addWork(song);
    } else {
      fields.city.value = drafts.get(byOrchestra.value)?.profile.city ?? byOrchestra.selectedOptions[0]?.dataset.city ?? '';
    }
    const count = event?.mediaIds.length ?? 0;
    element('workbench-media-note').textContent = count
      ? `本活动已关联 ${count} 项媒体，原记录会随导出一起保留。还可增加原发布方链接。`
      : '可添加已经公开的图片或节目单出处。获准展示的原件可以作为邮件附件发给站主。';
    element('workbench-media-fields').open = false;
    showWorks();
    updateSourceRequirements();
  }

  async function loadOrchestra() {
    loadRequest?.abort();
    const slug = byOrchestra.value;
    form.hidden = true;
    profileForm.hidden = true;
    element('edit-mode-label').hidden = true;
    element('edit-existing-label').hidden = true;
    hideResult();
    hideResult(profileResult,[profileDownload]);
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
          require(response.ok, '暂时无法读取本团档案。请稍后重试，或通过投稿页提交。');
          const data = await response.json();
          const arrays = name === 'profile' ? ['intro','sections','sourceLinks','officialLinks'] : [name];
          require(data.schemaVersion === 1 && data.orchestraSlug === slug && arrays.every((key) => Array.isArray(data[key])),
            '档案格式已发生变化，请刷新页面，或通过投稿页联系站主。');
          return data;
        };
        const [events, media, profile] = await Promise.all([load('events'),load('media'),load('profile')]);
        if (controller.signal.aborted) return;
        archive = {events,media,profile};
        drafts.set(slug,archive);
      }
      fillSelector(archive.events);
      fillForm();
      fillProfile(archive.profile);
      element('edit-mode-label').hidden = false;
      showMode();
      status.textContent = `已读取本团介绍和 ${archive.events.events.length} 条活动。`;
    } catch (error) {
      if (!controller.signal.aborted) status.textContent = error.message;
    }
  }

  function existingLinks(records, url, label) {
    const same = records.find((record) => record.url === url);
    const updated = [{...same,label,url},...records.filter((record) => record !== same)];
    require(updated.length <= 30, '该类链接已有 30 条，请合并已有链接或在邮件里注明补充项。');
    return updated;
  }

  function readProfile(prior) {
    const values = profileForm.elements;
    const draft = {...prior};
    for (const [field,label] of Object.entries(identityFields)) draft[field] = inputText(values[field].value,label,240);
    draft.summary = inputText(values.summary.value,'简介摘要',600);
    const collect = (field, separator, label, limit, required=false) => {
      const entries = values[field].value.split(separator).map((entry) => entry.trim()).filter(Boolean);
      require(entries.length <= 12 && (!required || entries.length), `${label}须填写${required ? ' 1 至 12 项' : '至多 12 项'}。`);
      return entries.map((entry) => inputText(entry,label,limit));
    };
    draft.intro = collect('intro',/\r?\n[^\S\r\n]*\r?\n+/,'简介正文',2400,true);
    draft.sections = collect('sections',/\r?\n/,'声部',80);
    if (prior.aliases || values.aliases.value.trim()) draft.aliases = collect('aliases',/\r?\n/,'公开别名',120);
    draft.sourceLinks = existingLinks(prior.sourceLinks,publicLink(values.sourceUrl.value,'主要资料来源'),
      inputText(values.sourceLabel.value,'主要来源名称',200));
    if (values.officialLabel.value.trim() || values.officialUrl.value.trim()) {
      draft.officialLinks = existingLinks(prior.officialLinks,publicLink(values.officialUrl.value,'官方入口'),
        inputText(values.officialLabel.value,'官方入口名称',200));
    }
    draft.state = values.ready.checked ? 'ready' : 'draft';
    if (JSON.stringify(draft) !== JSON.stringify(prior)) {
      const day = new Date();
      draft.updatedOn = `${day.getFullYear()}-${String(day.getMonth()+1).padStart(2,'0')}-${String(day.getDate()).padStart(2,'0')}`;
    }
    require(new TextEncoder().encode(`${JSON.stringify(draft,null,2)}\n`).length <= 128*1024,'生成的介绍超过可提交大小，请适当缩短后重试。');
    return draft;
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

    const oldLinks = prior?.sourceLinks ?? [];
    let sourceLinks = [...oldLinks];
    if (fields.sourceUrl.value.trim() || fields.sourceLabel.value.trim()) {
      const url = publicLink(fields.sourceUrl.value,'原始公告链接');
      sourceLinks = existingLinks(oldLinks,url,named('sourceLabel','主要来源名称',200));
    } else {
      require(canRetainSource(prior), '请填写主要来源名称和原始公告 HTTPS 链接。');
    }
    const programme = readProgramme();
    const event = {id:prior?.id ?? nextId(`${slug}-${date ?? 'undated'}`,all),
      title:named('title','活动名称',240),date,dateLabel,time,city:named('city','举办城市',240),venue:named('venue','演出场地',240),
      status:fields.status.value,description:named('description','活动说明',3000),programmeStatus:fields.programmeStatus.value,
      programme,sourceLinks,mediaIds:[...(prior?.mediaIds ?? [])]};
    if (utc) event.utcOffset = utc;
    // These reviewed facts are not editable fields and must survive an update.
    for (const key of ['sourceNote', 'programmeIsSinglePerformance']) {
      if (prior && Object.hasOwn(prior, key)) event[key] = prior[key];
    }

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
  mode.addEventListener('change',showMode);
  existing.addEventListener('change',() => {
    const archive = drafts.get(byOrchestra.value);
    fillForm(archive.events.events.find((event) => event.id === existing.value));
  });
  fields.programmeStatus.addEventListener('change',showWorks);
  form.addEventListener('input',() => { hideResult(); feedback.textContent = ''; updateSourceRequirements(); });
  fields.status.addEventListener('change', updateSourceRequirements);
  profileForm.addEventListener('input',() => { hideResult(profileResult,[profileDownload]); profileFeedback.textContent = ''; });
  profileForm.addEventListener('submit',(submission) => {
    submission.preventDefault();
    hideResult(profileResult,[profileDownload]);
    const slug = byOrchestra.value;
    const archive = drafts.get(slug);
    if (!archive) return;
    profileFeedback.textContent = '';
    try {
      const profile = readProfile(archive.profile);
      drafts.set(slug,{...archive,profile});
      fillProfile(profile);
      element('workbench-profile-label').textContent = `${profile.name} · ${profile.state === 'ready' ? '申请展示' : '保留为草稿'}`;
      element('workbench-profile-preview').textContent = JSON.stringify(profile,null,2);
      download(profileDownload,profile);
      profileResult.hidden = false;
      element('workbench-profile-title').focus();
    } catch (error) {
      profileFeedback.textContent = error.message;
    }
  });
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
      const updated = {...archive,events:{...archive.events,events:prior ? events.map((original) => original === prior ? event : original) : [...events,event]},
        media:{...archive.media,media}};
      require(new TextEncoder().encode(JSON.stringify(updated.events,null,2)).length < 512*1024
        && new TextEncoder().encode(JSON.stringify(updated.media,null,2)).length < 128*1024,'生成的目录超过可提交大小，请联系维护者归档。');
      drafts.set(slug,updated);
      fillSelector(updated.events,event.id);
      fillForm(event);
      element('workbench-result-label').textContent = `${event.title} · ${event.dateLabel} · 共 ${updated.events.events.length} 条本团活动`;
      element('workbench-preview').textContent = JSON.stringify(event,null,2);
      download(links[0],updated.events);
      download(links[1],updated.media);
      result.hidden = false;
      element('workbench-result-title').focus();
    } catch (error) {
      feedback.textContent = error.message;
    }
  });
  const params = new URL(location.href).searchParams;
  const requested = params.get('orchestra');
  if (params.get('mode') === 'profile') mode.value = 'profile';
  if ([...byOrchestra.options].some((option) => option.value === requested)) byOrchestra.value = requested;
  if (byOrchestra.value) loadOrchestra();
})();
