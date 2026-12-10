'use strict';

const repertoire = document.querySelector('[data-campus-repertoire]');

if (repertoire) {
  const form = repertoire.querySelector('[data-repertoire-form]');
  const count = repertoire.querySelector('[data-repertoire-count]');
  const empty = repertoire.querySelector('[data-repertoire-empty]');
  const keys = ['q', 'orchestra', 'year'];
  const fields = Object.fromEntries(keys.map(key => [key, form.elements.namedItem(key)]));
  const exact = form.elements.namedItem('exact');
  // Fall back to the previous search if an older cached page lacks the shared table.
  const foldHan = globalThis.GuoYueSearchFold || (value => value);
  const normalize = text => foldHan(text.normalize('NFKC')).toLocaleLowerCase().replace(/[《》「」“”]/g, '').trim();
  const titleKey = value => normalize(value).replace(/[^\p{L}\p{N}]/gu, '');
  const cards = [...repertoire.querySelectorAll('[data-repertoire-card]')].map(element => ({
    element,
    text: normalize(element.dataset.search),
    songs: [...element.querySelectorAll('[data-repertoire-song]')].map(song => ({
      element: song, text: normalize(song.dataset.repertoireSong), title: titleKey(song.dataset.repertoireTitle || ''),
    })),
  }));

  function applyFilters(saveState) {
    const query = fields.q.value.trim().slice(0, 100);
    const terms = normalize(query).split(/\s+/).filter(Boolean);
    const { orchestra, year } = fields;
    const titleQuery = exact?.checked ? titleKey(query) : '';
    let visibleCount = 0;
    for (const { element, text, songs } of cards) {
      const textMatches = !titleQuery && terms.every(term => text.includes(term));
      const matchedSongs = titleQuery
        ? songs.filter(song => song.title === titleQuery)
        : songs.filter(song => terms.every(term => `${text} ${song.text}`.includes(term)));
      const visible = (!orchestra.value || element.dataset.orchestra === orchestra.value)
        && (!year.value || element.dataset.year === year.value)
        && (textMatches || matchedSongs.length > 0);
      element.hidden = !visible;
      for (const song of songs) {
        const matched = visible && matchedSongs.includes(song) && (titleQuery || terms.some(term => song.text.includes(term)));
        song.element.classList.toggle('repertoire-match', matched);
      }
      if (visible) {
        visibleCount += 1;
        if (terms.length && !textMatches) element.open = true;
      }
    }
    empty.hidden = visibleCount > 0;
    count.textContent = `${visibleCount} 份节目记录`;
    if (saveState) {
      const url = new URL(location.href);
      for (const key of keys) {
        const value = key === 'q' ? query : fields[key].value;
        if (value) url.searchParams.set(key, value);
        else url.searchParams.delete(key);
      }
      if (exact?.checked) url.searchParams.set('match', 'title');
      else url.searchParams.delete('match');
      history.replaceState(null, '', url);
    }
  }

  function restoreFilters() {
    const parameters = new URLSearchParams(location.search);
    if (exact) exact.checked = parameters.get('match') === 'title';
    for (const key of keys) fields[key].value = (parameters.get(key) || '').slice(0, 100);
    for (const key of ['orchestra', 'year']) if (fields[key].selectedIndex < 0) fields[key].selectedIndex = 0;
    applyFilters(false);
  }

  form.addEventListener('submit', event => event.preventDefault());
  fields.q.addEventListener('input', () => applyFilters(true));
  form.addEventListener('change', () => applyFilters(true));
  form.addEventListener('reset', event => {
    event.preventDefault();
    for (const field of Object.values(fields)) field.value = '';
    if (exact) exact.checked = false;
    for (const card of cards) card.element.open = false;
    applyFilters(true);
    fields.q.focus();
  });
  window.addEventListener('popstate', restoreFilters);
  form.hidden = false;
  count.hidden = false;
  restoreFilters();
}
