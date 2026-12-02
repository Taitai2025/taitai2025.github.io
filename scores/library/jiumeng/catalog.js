/* All PDFs are available in the HTML; enhancement adds fast filters and pagination. */
(() => {
  'use strict';
  const PAGE_SIZE = 24;
  const normalize = value => String(value || '').normalize('NFKC').toLocaleLowerCase('zh-CN').replace(/[《》〈〉「」『』【】〖〗()（）:：·—,，。.!！?？]/g, ' ').replace(/\s+/g, ' ').trim();
  const words = value => normalize(value).split(' ').filter(Boolean);
  const matches = (item, state) => words(state.q).every(word => item.search.includes(word)) && (!state.collection || item.collections.includes(state.collection)) && (!state.ensemble || item.ensemble === state.ensemble) && (!state.resolution || item.resolution === state.resolution) && (!state.scope || item.scope === state.scope);
  const collator = new Intl.Collator('zh-CN', {numeric: true, sensitivity: 'base'});
  const compare = state => (a, b) => {
    if (state.sort === 'title') return collator.compare(a.title, b.title) || a.order - b.order;
    if (state.sort === 'pages') return a.pages - b.pages || a.order - b.order;
    return (state.collection ? (a.sequences[state.collection] ?? 1000000) - (b.sequences[state.collection] ?? 1000000) : 0) || a.order - b.order;
  };
  if (typeof module !== 'undefined' && module.exports) module.exports = {normalize, words, matches, compare, PAGE_SIZE};
  if (typeof document === 'undefined') return;
  const form = document.querySelector('[data-jfs-filters]');
  const list = document.getElementById('jfs-results');
  if (!form || !list) return;
  const fields = form.elements;
  const status = document.getElementById('jfs-status');
  const empty = document.getElementById('jfs-empty');
  const pagination = document.getElementById('jfs-pagination');
  const pageStatus = document.getElementById('jfs-page-status');
  const previous = document.querySelector('[data-jfs-prev]');
  const next = document.querySelector('[data-jfs-next]');
  const heading = document.getElementById('jfs-heading');
  const collectionLinks = [...document.querySelectorAll('[data-collection]')];
  const items = [...list.querySelectorAll('[data-score-id]')].map(node => ({
    node, id: node.dataset.scoreId, title: node.dataset.title || '', search: normalize(node.dataset.search),
    ensemble: node.dataset.ensemble, resolution: node.dataset.resolution, scope: node.dataset.scope || '',
    pages: Number(node.dataset.pages), order: Number(node.dataset.order),
    collections: JSON.parse(node.dataset.collections || '[]'), sequences: JSON.parse(node.dataset.sequences || '{}'),
  }));
  let page = 1;
  const field = name => fields.namedItem(name);
  const state = () => ({q: field('q').value, collection: field('collection').value, ensemble: field('ensemble').value, resolution: field('resolution').value, sort: field('sort').value, scope: field('scope').value});
  const setSelect = (name, value) => {
    const input = field(name);
    input.value = [...input.options].some(option => option.value === value) ? value : name === 'sort' ? 'source' : '';
  };
  const restore = () => {
    const params = new URLSearchParams(location.search);
    field('q').value = (params.get('q') || '').slice(0, 180);
    ['collection', 'ensemble', 'resolution', 'sort', 'scope'].forEach(name => setSelect(name, params.get(name) || ''));
    page = Math.max(1, Math.min(100000, Number.parseInt(params.get('page'), 10) || 1));
  };
  const writeUrl = current => {
    const url = new URL(location.href);
    ['q', 'collection', 'ensemble', 'resolution', 'sort', 'scope', 'page'].forEach(name => url.searchParams.delete(name));
    ['q', 'collection', 'ensemble', 'resolution', 'scope'].forEach(name => { if (current[name].trim()) url.searchParams.set(name, current[name].trim()); });
    if (current.sort !== 'source') url.searchParams.set('sort', current.sort);
    if (page > 1) url.searchParams.set('page', String(page));
    // A previous selected record should not remain highlighted after filtering.
    if (url.hash.startsWith('#score-') && ![...list.children].some(node => '#' + node.id === url.hash)) url.hash = '';
    try { history.replaceState(null, '', url.pathname + url.search + url.hash); } catch (_) { /* File previews retain local filtering. */ }
  };
  const update = ({persist = true, focus = false, honorHash = false} = {}) => {
    const current = state();
    const found = items.filter(item => matches(item, current)).sort(compare(current));
    const pages = Math.max(1, Math.ceil(found.length / PAGE_SIZE));
    if (honorHash && location.hash.startsWith('#score-')) {
      const index = found.findIndex(item => 'score-' + item.id === decodeURIComponent(location.hash.slice(1)));
      if (index >= 0) page = Math.floor(index / PAGE_SIZE) + 1;
    }
    page = Math.min(pages, Math.max(1, page));
    const start = (page - 1) * PAGE_SIZE;
    list.replaceChildren(...found.slice(start, start + PAGE_SIZE).map(item => item.node));
    empty.hidden = found.length > 0;
    pagination.hidden = found.length <= PAGE_SIZE;
    previous.disabled = page === 1;
    next.disabled = page === pages;
    pageStatus.textContent = `第 ${page} / ${pages} 页`;
    const label = field('collection').selectedOptions[0]?.textContent.replace(/（\d+）$/, '') || '全部总谱';
    heading.textContent = label;
    collectionLinks.forEach(link => {
      if (link.dataset.collection === current.collection) link.setAttribute('aria-current', 'true');
      else link.removeAttribute('aria-current');
    });
    const totalPages = found.reduce((sum, item) => sum + item.pages, 0);
    status.textContent = found.length > PAGE_SIZE ? `找到 ${found.length.toLocaleString('zh-CN')} 份 PDF · 显示 ${start + 1}–${Math.min(start + PAGE_SIZE, found.length)} 份` : `找到 ${found.length.toLocaleString('zh-CN')} 份 PDF · ${totalPages.toLocaleString('zh-CN')} 页`;
    if (persist) writeUrl(current);
    if (focus) { heading.focus({preventScroll: true}); heading.scrollIntoView?.({block: 'start', behavior: 'auto'}); }
  };
  const refilter = () => { page = 1; update(); };
  form.addEventListener('input', refilter);
  form.addEventListener('change', refilter);
  form.addEventListener('submit', event => { event.preventDefault(); refilter(); });
  form.addEventListener('reset', () => queueMicrotask(() => { page = 1; update(); field('q').focus(); }));
  document.querySelector('[data-jfs-clear]')?.addEventListener('click', () => form.reset());
  collectionLinks.forEach(link => link.addEventListener('click', event => {
    if (event.button !== 0 || event.metaKey || event.ctrlKey || event.shiftKey || event.altKey) return;
    event.preventDefault();
    setSelect('collection', link.dataset.collection);
    page = 1;
    update({focus: true});
  }));
  previous.addEventListener('click', () => { page -= 1; update({focus: true}); });
  next.addEventListener('click', () => { page += 1; update({focus: true}); });
  addEventListener('popstate', () => { restore(); update({persist: false, honorHash: true}); });
  addEventListener('hashchange', () => update({persist: false, honorHash: true}));
  restore();
  update({persist: false, honorHash: true});
  form.hidden = false;
})();
