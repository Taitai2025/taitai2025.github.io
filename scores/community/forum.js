(() => {
  const forum = document.querySelector('[data-forum]');
  if (!forum) return;

  const form = forum.querySelector('[data-forum-filter]');
  const list = forum.querySelector('[data-forum-list]');
  const status = forum.querySelector('[data-forum-status]');
  const q = form.elements.namedItem('q');
  const section = form.elements.namedItem('section');
  const options = [...section.options];
  const labels = new Map(options.filter(option => option.dataset.category)
    .map(option => [option.dataset.category, option.textContent]));
  const repository = 'https://github.com/Taitai2025/taitai2025.github.io/discussions/';
  const formatDate = new Intl.DateTimeFormat('zh-CN', {timeZone: 'Asia/Shanghai'});
  let threads;
  let liveReady = false;
  let livePending = true;
  let liveFailed = false;

  const normalized = value => {
    const text = value.normalize('NFKC');
    return (globalThis.GuoYueSearchFold?.(text) ?? text).trim().toLocaleLowerCase();
  };
  const valid = item => item && Number.isSafeInteger(item.number) && item.number > 0
    && typeof item.title === 'string' && item.title.length <= 300
    && typeof item.author === 'string' && item.author.length <= 80
    && typeof item.category === 'string' && item.category.length <= 80
    && Number.isSafeInteger(item.replies) && item.replies >= 0
    && typeof item.updated === 'string' && Number.isFinite(Date.parse(item.updated));

  function render() {
    if (!threads) return;
    const query = normalized(q.value);
    const category = section.selectedOptions[0]?.dataset.category;
    const matches = threads.filter(item => (!category || item.category === category)
      && normalized([item.title, item.author, labels.get(item.category) || item.category].join(' ')).includes(query));
    list.replaceChildren(...matches.map(item => {
      const row = document.createElement('li');
      const link = document.createElement('a');
      link.className = 'forum-thread-title';
      link.href = repository + item.number;
      link.textContent = item.title;
      const details = [labels.get(item.category) || item.category, item.author || '作者未显示', item.replies + ' 条讨论回复'];
      const info = document.createElement('small');
      info.textContent = details.join(' · ');
      const time = document.createElement('time');
      time.dateTime = item.updated;
      time.textContent = formatDate.format(new Date(item.updated));
      row.append(link, info, time);
      return row;
    }));
    const result = matches.length ? '显示 ' + matches.length + ' 个近期话题。' : '没找到符合条件的近期话题。可以清空关键词，或到分区浏览更多讨论。';
    const freshness = liveReady ? '' : livePending ? ' 正在获取最新讨论。'
      : liveFailed ? ' 当前是上次保存的内容，可到分区查看最新讨论。' : '';
    status.textContent = result + freshness;
  }

  function readLocation() {
    const params = new URLSearchParams(location.search);
    q.value = (params.get('q') || '').slice(0, 100);
    const selected = params.get('section');
    section.value = options.some(option => option.value === selected) ? selected : '';
    render();
  }

  function syncLocation() {
    const current = new URL(location.href);
    for (const field of [q, section]) {
      if (field.value) current.searchParams.set(field.name, field.value);
      else current.searchParams.delete(field.name);
    }
    window.history.replaceState(null, '', current);
    render();
  }

  function accept(index, live = false) {
    if (index?.version !== 1 || !Array.isArray(index.threads) || index.threads.length > 60
        || !index.threads.every(valid)) throw Error('Malformed discussion index');
    if (!live && liveReady) return;
    const found = new Map(index.threads.map(item => [item.number, item]));
    threads = [...found.values()].sort((a,b) => b.updated.localeCompare(a.updated));
    if (live) liveReady = true;
    form.hidden = false;
    render();
  }

  async function load(url) {
    const controller = typeof AbortController === 'function' ? new AbortController() : null;
    let timer;
    try {
      return await Promise.race([
        (async () => {
          const response = await fetch(url, {credentials: 'omit', ...(controller ? {signal: controller.signal} : {})});
          if (!response.ok) throw Error('Discussion index unavailable');
          return response.json();
        })(),
        new Promise((resolve, reject) => {
          timer = window.setTimeout(() => {
            controller?.abort();
            reject(Error('Discussion index timed out'));
          }, 5500);
        }),
      ]);
    } finally { window.clearTimeout(timer); }
  }

  form.addEventListener('submit', event => {event.preventDefault(); syncLocation();});
  form.addEventListener('input', syncLocation);
  window.addEventListener('popstate', readLocation);
  readLocation();
  let initialLoaded = false;
  try {
    const initial = forum.querySelector('[data-forum-initial]');
    if (initial) { accept(JSON.parse(initial.textContent)); initialLoaded = true; }
  } catch {}
  // The generated page already contains a useful offline list. Older cached
  // pages can load their snapshot alongside the live feed, never ahead of it.
  if (!initialLoaded) {
    load(forum.dataset.snapshot).then(index => accept(index)).catch(() => {});
  }
  load(forum.dataset.feed).then(index => accept(index, true)).catch(() => {
    liveFailed = true;
  }).finally(() => {
    livePending = false;
    if (threads) render();
    else status.textContent = '最新讨论暂时没能更新。下方话题和分区入口仍可打开。';
  });
})();

(() => {
  const panel = document.querySelector('[data-forum-signature]');
  if (!panel) return;
  const form = panel.querySelector('[data-signature-form]');
  const fields = ['school', 'instrument', 'nickname'].map(key => form.elements.namedItem(key));
  const output = form.querySelector('output');
  const preview = form.querySelector('[data-signature-preview]');
  const status = form.querySelector('[data-signature-status]');
  const copy = form.querySelector('[data-signature-copy]');
  const key = 'guoyue-forum-signature-v1';
  let revision = 0;
  let copying = false;

  function show(parts) {
    revision += 1;
    output.textContent = parts.join('-');
    preview.hidden = !parts.length;
    copy.disabled = copying || !parts.length;
  }

  try {
    const saved = JSON.parse(localStorage.getItem(key));
    if (Array.isArray(saved) && saved.length === fields.length
        && saved.every((part, index) => typeof part === 'string' && part.trim() && part.length <= fields[index].maxLength)) {
      fields.forEach((field, index) => {field.value = saved[index];});
      show(saved);
    }
  } catch {}

  form.addEventListener('submit', event => {
    event.preventDefault();
    const parts = fields.map(field => field.value.trim());
    const empty = parts.findIndex(part => !part);
    if (empty !== -1) {
      status.textContent = '请补齐大学、乐器和昵称。';
      fields[empty].focus();
      return;
    }
    show(parts);
    try {
      localStorage.setItem(key, JSON.stringify(parts));
      status.textContent = '已保存在当前浏览器。';
    } catch {
      status.textContent = '当前浏览器无法保存，仍可复制本次生成的签名。';
    }
  });
  form.addEventListener('input', () => {
    if (output.textContent) {
      show([]);
      status.textContent = '信息已修改，请保存签名后再复制。';
    }
  });
  copy.addEventListener('click', async () => {
    const text = output.textContent;
    const current = revision;
    if (copying || copy.disabled || !text) return;
    const hadFocus = document.activeElement === copy;
    let restoreCopyFocus = false;
    copying = true;
    copy.disabled = true;
    const done = () => { status.textContent = '已复制。发帖时可粘贴在正文末尾。'; };
    try {
      if (!navigator.clipboard?.writeText) throw Error('Clipboard unavailable');
      await navigator.clipboard.writeText(text);
      if (current === revision) done();
    } catch {
      if (current !== revision) return;
      let selected = false;
      try {
        const selection = window.getSelection();
        const range = document.createRange();
        output.setAttribute('tabindex', '-1');
        output.focus();
        range.selectNodeContents(output);
        selection.removeAllRanges();
        selection.addRange(range);
        selected = selection.toString() === text;
        if (selected && document.execCommand?.('copy')) {
          done();
          restoreCopyFocus = true;
          return;
        }
      } catch {}
      status.textContent = selected ? '已选中签名，可以用复制快捷键或长按复制。'
        : '请选中上方的签名，用复制快捷键或长按复制。';
    } finally {
      copying = false;
      copy.disabled = !output.textContent;
      if (current === revision && !copy.disabled
          && (restoreCopyFocus || (hadFocus && document.activeElement === document.body))) copy.focus();
    }
  });
  form.addEventListener('reset', () => {
    try {localStorage.removeItem(key);} catch {}
    show([]);
    status.textContent = '已清除签名。';
  });
  panel.hidden = false;
})();
