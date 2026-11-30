(() => {
  const finder = document.querySelector('[data-campus-finder]');
  if (!finder) return;

  const form = finder.querySelector('[data-campus-filter]');
  const group = form.elements.namedItem('orchestra');
  const history = form.elements.namedItem('archive');
  const cards = [...finder.querySelectorAll('[data-campus-event]')];
  const status = finder.querySelector('[data-campus-status]');
  const feeds = finder.querySelector('[data-campus-feed]');
  const feedNote = finder.querySelector('[data-campus-feed-note]');
  if (!cards.length && !feeds) return;

  function dayInLocalTime(now) {
    const twoDigits = number => String(number).padStart(2, '0');
    return `${now.getFullYear()}-${twoDigits(now.getMonth() + 1)}-${twoDigits(now.getDate())}`;
  }

  function render() {
    const now = new Date();
    const today = dayInLocalTime(now);
    let shown = 0;
    for (const card of cards) {
      const date = card.dataset.campusDate;
      const passed = date.includes('T') ? new Date(date) < now : date && date < today;
      card.hidden = Boolean((group.value && card.dataset.campusEvent !== group.value) || (passed && !history.checked));
      shown += Number(!card.hidden);
    }
    status.textContent = shown ? `显示 ${shown} 项演出公告。` : '当前筛选下暂无演出公告。';

    const feed = group.selectedOptions[0].dataset.feed;
    if (feeds && feedNote) {
      feeds.hidden = !feed;
      feedNote.hidden = !feed;
      if (feed) {
        const address = new URL(feed, location.origin);
        const subscription = feeds.querySelector('[data-campus-subscribe]');
        subscription.href = `webcal://${address.host}${address.pathname}`;
        subscription.textContent = group.value ? '订阅本团日历' : '订阅各校日历';
        feeds.querySelector('[data-campus-download]').href = address.href;
      }
    }
  }

  function readLocation() {
    const params = new URLSearchParams(location.search);
    const requested = params.get('orchestra');
    group.value = [...group.options].some(option => option.value === requested) ? requested : '';
    history.checked = params.get('archive') === '1';
    render();
  }

  form.addEventListener('submit', event => event.preventDefault());
  form.addEventListener('change', () => {
    const url = new URL(location.href);
    if (group.value) url.searchParams.set('orchestra', group.value);
    else url.searchParams.delete('orchestra');
    if (history.checked) url.searchParams.set('archive', '1');
    else url.searchParams.delete('archive');
    window.history.replaceState(null, '', url);
    render();
  });
  window.addEventListener('popstate', readLocation);
  form.hidden = false;
  readLocation();
})();
