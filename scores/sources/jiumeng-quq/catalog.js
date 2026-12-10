/* Progressive enhancement: every source entry is readable before this script runs. */
(() => {
  'use strict';
  const foldHan = globalThis.GuoYueSearchFold || (value => value);
  const normalize = (value) => foldHan(String(value || '').normalize('NFKC')).toLocaleLowerCase('zh-CN').replace(/[《》〈〉「」『』【】〖〗()（）:：·—,，。.!！?？]/g, ' ').replace(/\s+/g, ' ').trim();
  const terms = (query) => normalize(query).split(' ').filter(Boolean);
  const matches = (record, state) => terms(state.q).every(term => normalize(record.search).includes(term)) && (!state.kind || state.kind === record.kind) && (!state.collection || record.collections.includes(state.collection)) && (!state.priority || record.priority);
  const dateNumber = (value) => /^\d{4}-\d{2}-\d{2}$/.test(value) ? Number(value.replace(/-/g, '')) : 0;
  const compare = (mode) => (a, b) => (mode === 'priority' ? Number(b.priority) - Number(a.priority) : mode === 'newest' ? dateNumber(b.posted) - dateNumber(a.posted) : 0) || a.order - b.order;
  if (typeof module !== 'undefined' && module.exports) module.exports = {normalize, terms, matches, compare, dateNumber};
  if (typeof document === 'undefined') return;
  const form = document.querySelector('[data-jm-filters]');
  const results = document.getElementById('jm-results');
  if (!form || !results) return;
  const status = document.getElementById('jm-status');
  const empty = document.getElementById('jm-empty');
  const fields = form.elements;
  const records = Array.from(results.querySelectorAll('[data-video-id]')).map((node) => ({node, search: node.dataset.search || '', kind: node.dataset.kind || '', collections: JSON.parse(node.dataset.collections || '[]'), priority: node.dataset.priority === 'true', order: Number(node.dataset.order), posted: node.dataset.posted || ''}));
  const params = new URLSearchParams(location.search);
  fields.q.value = (params.get('q') || '').slice(0, 180);
  ['kind', 'collection', 'sort'].forEach((name) => {
    const field = fields[name];
    if (field && Array.from(field.options).some(option => option.value === params.get(name))) field.value = params.get(name);
  });
  fields.priority.checked = params.get('priority') === '1';
  let lastSort = '';
  const update = (writeUrl = true) => {
    const state = {q: fields.q.value, kind: fields.kind.value, collection: fields.collection?.value || '', priority: fields.priority.checked, sort: fields.sort.value};
    if (lastSort !== state.sort) {
      const fragment = document.createDocumentFragment();
      records.slice().sort(compare(state.sort)).forEach(record => fragment.append(record.node));
      results.append(fragment);
      lastSort = state.sort;
    }
    let visible = 0;
    records.forEach(record => { const show = matches(record, state); record.node.hidden = !show; if (show) visible += 1; });
    const filtered = Boolean(state.q.trim() || state.kind || state.collection || state.priority);
    status.textContent = filtered ? `找到 ${visible} 条 / 共 ${records.length} 条视频入口` : `共 ${records.length} 条视频入口`;
    empty.hidden = visible > 0;
    if (writeUrl) {
      const url = new URL(location.href);
      ['q', 'kind', 'collection', 'priority', 'sort'].forEach(name => url.searchParams.delete(name));
      if (state.q.trim()) url.searchParams.set('q', state.q.trim());
      if (state.kind) url.searchParams.set('kind', state.kind);
      if (state.collection) url.searchParams.set('collection', state.collection);
      if (state.priority) url.searchParams.set('priority', '1');
      if (state.sort !== 'priority') url.searchParams.set('sort', state.sort);
      try { history.replaceState(null, '', url.pathname + url.search + url.hash); } catch (_) { /* File previews still filter without URL persistence. */ }
    }
  };
  form.addEventListener('input', () => update());
  form.addEventListener('change', () => update());
  form.addEventListener('submit', event => { event.preventDefault(); update(); });
  form.addEventListener('reset', () => { queueMicrotask(() => { update(); fields.q.focus(); }); });
  update(false);
  form.hidden = false;
})();
