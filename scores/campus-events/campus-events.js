/* Campus subscriptions include archived, precisely dated events. A year or
   month alone never creates an appointment. Search still finds those entries. */
(() => {
  const finder = document.querySelector('[data-campus-finder]');
  if (!finder) return;
  const form = finder.querySelector('[data-campus-filter]');
  const group = form.elements.orchestra;
  const history = form.elements.archive;
  const query = form.elements.q;
  const status = finder.querySelector('[data-campus-status]');
  const feeds = finder.querySelector('[data-campus-feed]');
  const feedNote = finder.querySelector('[data-campus-feed-note]');
  const list = finder.querySelector('.campus-run');
  const fold = globalThis.GuoYueSearchFold || (value => value);
  const clean = value => fold(value.normalize('NFKC')).toLocaleLowerCase().replace(/[《》「」“”·]/gu, '').trim();
  const cards = [...finder.querySelectorAll('[data-campus-event]')].map(el => ({
    el, keywords: clean(el.dataset.terms + ' ' + el.querySelector('.campus-when').textContent),
  }));
  function render() {
    const now = new Date();
    const today = [now.getFullYear(), String(now.getMonth() + 1).padStart(2,'0'), String(now.getDate()).padStart(2,'0')].join('-');
    const terms = clean(query.value).split(/\s+/u).filter(Boolean);
    const upcoming = [], past = [];
    for (const {el, keywords} of cards) {
      const date = el.dataset.campusDate;
      const passed = el.dataset.state !== 'scheduled' ||
        (date.includes('T') ? new Date(date) <= now : date && date < today);
      el.hidden = Boolean((group.value && el.dataset.campusEvent !== group.value) ||
        !terms.every(term => keywords.includes(term)) || (passed && !history.checked));
      if (el.dataset.state === 'scheduled') el.querySelector('small').textContent = passed ? '往期公告' : '演出公告';
      if (!el.hidden) (passed ? past : upcoming).push(el);
    }
    const ordered = [...upcoming.sort((a,b) => a.dataset.campusDate.localeCompare(b.dataset.campusDate)), ...past];
    const visible = [...list.children].filter(node => !node.hidden);
    if (ordered.some((el,index) => el !== visible[index])) list.append(...ordered);
    status.textContent = ordered.length ? (upcoming.length ? upcoming.length + ' 项演出公告' + (past.length ? ' · ' : '') : '') +
      (past.length ? past.length + ' 项往期记录' : '') :
      (history.checked ? '未找到记录，请更换关键词或乐团。' : '暂无符合条件的新公告，可勾选「包含往期」查看演出记录。');
    const feed = group.selectedOptions[0].dataset.feed;
    if (feeds && feedNote) {
      feeds.hidden = feedNote.hidden = !feed;
      if (feed) {
        const url = new URL(feed, location.origin);
        const link = feeds.querySelector('[data-campus-subscribe]');
        link.href = 'webcal://' + url.host + url.pathname;
        link.textContent = group.value ? '订阅本团日历' : '订阅各校日历';
        feeds.querySelector('[data-campus-download]').href = url.href;
      }
    }
  }
  function readLocation() {
    const params = new URLSearchParams(location.search);
    const requested = params.get('orchestra');
    group.value = [...group.options].some(option => option.value === requested) ? requested : '';
    history.checked = params.get('archive') !== '0';
    query.value = (params.get('q') || '').slice(0,120);
    render();
  }
  function update() {
    const url = new URL(location.href);
    for (const [key,value] of [['orchestra',group.value], ['archive',history.checked ? '' : '0'], ['q',query.value.trim()]]) {
      if (value) url.searchParams.set(key,value);
      else url.searchParams.delete(key);
    }
    if (url.href !== location.href) window.history.replaceState(null,'',url);
    render();
  }
  form.addEventListener('submit', event => event.preventDefault());
  form.addEventListener('change',update);
  query.addEventListener('input',update);
  form.addEventListener('reset', () => setTimeout(() => { update(); query.focus(); },0));
  window.addEventListener('popstate',readLocation);
  window.addEventListener('pageshow',render);
  document.addEventListener('visibilitychange', () => { if (!document.hidden) render(); });
  form.hidden = false;
  readLocation();
})();
