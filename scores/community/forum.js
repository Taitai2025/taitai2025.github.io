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

  const normalized = value => value.normalize('NFKC').trim().toLocaleLowerCase();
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
    status.textContent = matches.length ? '显示 ' + matches.length + ' 个近期话题。' : '近期列表里暂无符合条件的话题。可到对应版块浏览完整讨论。';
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

  async function update(url) {
    const response = await fetch(url, {credentials: 'omit', signal: AbortSignal.timeout(5500)});
    if (!response.ok) throw Error('Discussion index unavailable');
    const index = await response.json();
    if (index?.version !== 1 || !Array.isArray(index.threads) || index.threads.length > 60
        || !index.threads.every(valid)) throw Error('Malformed discussion index');
    const found = new Map(index.threads.map(item => [item.number, item]));
    threads = [...found.values()].sort((a,b) => b.updated.localeCompare(a.updated));
    form.hidden = false;
    render();
  }

  form.addEventListener('submit', event => {event.preventDefault(); syncLocation();});
  form.addEventListener('input', syncLocation);
  window.addEventListener('popstate', readLocation);
  readLocation();
  update(forum.dataset.snapshot).catch(() => {}).then(() => update(forum.dataset.feed)).catch(() => {
    if (!threads) status.textContent = '实时列表暂不可用，可通过分区入口查看所有讨论。';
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

  function show(parts) {
    output.textContent = parts.join('-');
    preview.hidden = !parts.length;
    copy.disabled = !parts.length;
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
  copy.addEventListener('click', async () => {
    try {
      await navigator.clipboard.writeText(output.textContent);
      status.textContent = '已复制。发帖时可粘贴在正文末尾。';
    } catch {
      status.textContent = '请选中上方的签名手动复制。';
    }
  });
  form.addEventListener('reset', () => {
    try {localStorage.removeItem(key);} catch {}
    show([]);
    status.textContent = '已清除签名。';
  });
  panel.hidden = false;
})();
