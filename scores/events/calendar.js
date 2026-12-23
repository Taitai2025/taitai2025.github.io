/* Public performance metadata. Browser clock controls date filters; no location tracking. */
(() => {
  'use strict';
  const form = document.querySelector('#event-filters');
  if (!form) return;
  const subscriptionAddress = document.querySelector('#calendar-subscription-address');
  const subscriptionCopy = document.querySelector('#calendar-subscription-copy');
  const subscriptionFeedback = document.querySelector('#calendar-subscription-feedback');
  if (subscriptionCopy) {
    subscriptionCopy.hidden = false;
    subscriptionCopy.addEventListener('click', async () => {
      try {
        await navigator.clipboard.writeText(subscriptionAddress.value);
        subscriptionFeedback.textContent = '已复制订阅地址。';
      } catch {
        subscriptionAddress.focus();
        subscriptionAddress.select();
        subscriptionFeedback.textContent = '订阅地址已选中，可手动复制。';
      }
    });
  }
  const list = document.querySelector('#event-list');
  const cards = [...list.querySelectorAll('[data-event]')];
  // Fall back to the previous search if an older cached page lacks the shared table.
  const foldHan = globalThis.GuoYueSearchFold || (value => value);
  const normalize = value => foldHan(value.normalize('NFKC')).toLocaleLowerCase().replace(/[《》「」“”·]/gu, '').trim();
  const keywords = new Map(cards.map(card => [card, normalize(card.dataset.search)]));
  const status = document.querySelector('#event-status');
  const empty = document.querySelector('#event-empty');
  const exportButton = document.querySelector('#export-filtered');
  const exportRetry = document.querySelector('#calendar-export-retry');
  const exportFeedback = document.querySelector('#calendar-export-feedback');
  const calendarDay = new Intl.DateTimeFormat('en-CA', { timeZone: 'Asia/Shanghai', year: 'numeric', month: '2-digit', day: '2-digit' });
  const iso = date => date.toISOString().slice(0, 10);
  const add = (d, days) => { const x = new Date(`${d}T00:00:00Z`); x.setUTCDate(x.getUTCDate() + days); return iso(x); };
  function needsReview(state, verifiedDate, today) {
    const age = (Date.parse(today) - Date.parse(verifiedDate)) / 86400000;
    return state !== 'source-verified' || !Number.isFinite(age) || age > 14;
  }
  const names = ['q', 'city', 'period', 'from', 'to', 'kind', 'freshness'];
  let matches = new Map(), eventsById = null;
  let clockTimer = null;
  const parameters = new URLSearchParams(location.search);
  for (const name of names) {
    const control = form.elements.namedItem(name), value = parameters.get(name);
    if (value && value.length <= 120 && (control.tagName !== 'SELECT' || [...control.options].some(o => o.value === value))) control.value = value;
  }
  const picker = document.querySelector('.date-picker');
  const monthName = document.querySelector('#calendar-month');
  const grid = document.querySelector('.month-days');
  const dateFields = form.querySelector('.calendar-range');
  const totalLine = document.querySelector('#show-totals');
  const smallScreen = window.matchMedia?.('(max-width: 850px)');
  const period = form.elements.period;
  const firstDay = form.elements.from;
  const lastDay = form.elements.to;
  const schedule = new Map(cards.map(card => [card, JSON.parse(card.dataset.starts).sort()]));
  const monthOffset = (key, n) => {
    const [y, m] = key.split('-').map(Number);
    return iso(new Date(Date.UTC(y, m - 1 + n, 1))).slice(0, 7);
  };
  let month = '';
  function renderMonth(dates, today, lastMonth) {
    if (!picker) return;
    const current = today.slice(0, 7);
    const selected = period.value === 'custom' ? firstDay.value : '';
    const preferred = (selected || (period.value === 'next' ? monthOffset(current, 1) : current)).slice(0, 7);
    month = preferred >= current && preferred <= lastMonth ? preferred : current;
    const [year, number] = month.split('-').map(Number);
    const heading = year + ' 年 ' + number + ' 月';
    if (monthName.textContent !== heading) monthName.textContent = heading;
    picker.querySelector('[data-month-step="-1"]').disabled = month <= current;
    picker.querySelector('[data-month-step="1"]').disabled = month >= lastMonth;
    const offset = (new Date(month + '-01T00:00:00Z').getUTCDay() + 6) % 7;
    const maxDay = new Date(Date.UTC(year, number, 0)).getUTCDate();
    const previous = grid.contains(document.activeElement) && document.activeElement.dataset.pickDay;
    const cells = document.createDocumentFragment();
    for (let day = 1; day <= maxDay; day++) {
      const key = month + '-' + String(day).padStart(2, '0');
      const count = dates.get(key) || 0;
      const cell = document.createElement('button');
      cell.type = 'button';
      if (day === 1) cell.style.gridColumnStart = offset + 1;
      cell.textContent = String(day);
      cell.dataset.pickDay = key;
      cell.title = number + '月' + day + '日 · ' + count + ' 场';
      cell.setAttribute('aria-label', heading + day + ' 日，' + count + ' 场演出');
      if (key === today) cell.setAttribute('aria-current', 'date');
      cell.disabled = !count;
      if (count) cell.setAttribute('aria-pressed', String(key === selected && key === lastDay.value));
      cells.append(cell);
    }
    grid.replaceChildren(cells);
    if (previous) grid.querySelector('[data-pick-day="' + previous + '"]:enabled')?.focus({preventScroll: true});
  }
  function chooseDates(from = '', to = '') {
    period.value = from ? 'custom' : 'upcoming';
    firstDay.value = from;
    lastDay.value = to;
    apply();
  }
  if (picker) {
    const resize = () => { picker.open = !smallScreen?.matches; };
    picker.hidden = false;
    resize();
    smallScreen?.addEventListener?.('change', resize);
    picker.addEventListener('click', event => {
      const target = event.target.closest('button');
      if (!target || target.disabled) return;
      const {monthStep, pickDay, allDays} = target.dataset;
      if (monthStep) {
        const next = monthOffset(month, Number(monthStep));
        chooseDates(next + '-01', add(monthOffset(next, 1) + '-01', -1));
        if (target.disabled) picker.querySelector('[data-month-step]:enabled')?.focus({preventScroll:true});
      } else if (pickDay) {
        if (target.getAttribute('aria-pressed') === 'true') {
          chooseDates(month + '-01', add(monthOffset(month, 1) + '-01', -1));
        } else chooseDates(pickDay, pickDay);
      } else if (allDays !== undefined) {
        chooseDates();
      }
      if (smallScreen?.matches && !monthStep) {
        picker.open = false;
        picker.querySelector('summary').focus({preventScroll:true});
      }
    });
  }
  function revealSection() {
    if (location.hash === '#sources') {
      const notice = document.querySelector('#sources');
      if (notice) notice.open = true;
    }
    if (!/^#event-[a-f0-9]+$/.test(location.hash)) return;
    const target = document.getElementById(location.hash.slice(1));
    if (target && !target.hidden) target.scrollIntoView?.({block: 'start'});
    else {
      // Permalinks continue to resolve after a performance drops out of the upcoming list.
      const archive = new URL('programmes/' + location.hash, location.href);
      location.replace(archive.href);
    }
  }
  window.addEventListener('hashchange', revealSection);
  document.querySelector('a[href="#sources"]')?.addEventListener('click', () => {
    document.querySelector('#sources').open = true;
  });
  function interval(today) {
    const period = form.elements.period.value;
    let from = today, to = '9999-12-31';
    if (/^\d+$/.test(period)) to = add(today, Number(period) - 1);
    if (period === 'month') { from = `${today.slice(0, 7)}-01`; to = iso(new Date(Date.UTC(Number(today.slice(0, 4)), Number(today.slice(5, 7)), 0))); }
    if (period === 'next') { const d = new Date(`${today}T00:00:00Z`); from = iso(new Date(Date.UTC(d.getUTCFullYear(), d.getUTCMonth() + 1, 1))); to = iso(new Date(Date.UTC(d.getUTCFullYear(), d.getUTCMonth() + 2, 0))); }
    if (period === 'custom') { from = form.elements.from.value || today; to = form.elements.to.value || '9999-12-31'; }
    return [from < today ? today : from, to];
  }
  function stopClockRefresh() {
    if (clockTimer !== null) clearTimeout(clockTimer);
    clockTimer = null;
  }
  function scheduleClockRefresh(now, today) {
    stopClockRefresh();
    if (document.hidden) return;
    let nextBoundary = Date.parse(add(today, 1) + 'T00:00:00+08:00');
    for (const card of cards) {
      for (const start of schedule.get(card)) {
        const time = Date.parse(start);
        if (time > now.getTime() && time < nextBoundary) nextBoundary = time;
      }
    }
    // A short cap also tolerates wall-clock changes; hidden pages schedule nothing.
    // Refresh just after a boundary, with a finite delay well below timer overflow.
    const delay = Math.min(60_000, Math.max(25, nextBoundary - now.getTime() + 25));
    clockTimer = setTimeout(() => {
      clockTimer = null;
      if (document.hidden) return;
      const current = new Date();
      if (current.getTime() >= nextBoundary || current.getTime() < now.getTime()) apply();
      else scheduleClockRefresh(current, calendarDay.format(current));
    }, delay);
  }
  function apply() {
    const terms = normalize(form.elements.q.value).split(/\s+/u).filter(Boolean);
    const city = form.elements.city.value, kind = form.elements.kind.value, freshness = form.elements.freshness.value;
    const now = new Date();
    const today = calendarDay.format(now);
    const [from, to] = interval(today);
    if (dateFields) dateFields.hidden = period.value !== 'custom';
    const monthCounts = new Map(), scheduledCities = new Set();
    let shows = 0, sessions = 0, exportable = 0, totalSessions = 0, lastMonth = today.slice(0, 7);
    matches = new Map();
    const visibleCards = [];
    for (const card of cards) {
      const stale = needsReview(card.dataset.review, card.dataset.verified, today);
      card.dataset.stale = String(stale);
      const badge = card.querySelector('.calendar-check');
      const ticketing = card.dataset.sourceChannel === 'ticketing' || badge.textContent === '售票方公告已核验';
      badge.textContent = stale ? '待再次核对' : card.dataset.crossCheck ? '排期交叉核对' : ticketing ? '售票方公告已核验' : '官方来源已核验';
      const download = card.querySelector('[data-calendar-download]');
      const reviewNote = card.querySelector('[data-calendar-review]');
      if (download) download.hidden = stale;
      if (reviewNote) reviewNote.hidden = !stale;
      const inScope = terms.every(term => keywords.get(card).includes(term)) &&
        (!city || card.dataset.city === city) && (!kind || card.dataset.kind === kind) &&
        (!freshness || (freshness === 'fresh' ? !stale : stale));
      const dates = [];
      for (const start of schedule.get(card)) {
        if (Date.parse(start) <= now.getTime()) continue;
        totalSessions++;
        scheduledCities.add(card.dataset.city);
        const day = start.slice(0, 10);
        if (day.slice(0, 7) > lastMonth) lastMonth = day.slice(0, 7);
        if (!inScope) continue;
        monthCounts.set(day, (monthCounts.get(day) || 0) + 1);
        if (day >= from && day <= to) dates.push(start);
      }
      const visible = dates.length > 0;
      card.hidden = !visible;
      if (visible) {
        shows++;
        sessions += dates.length;
        if (!stale) {
          matches.set(card.dataset.event, dates);
          exportable += dates.length;
        }
      }
      for (const time of card.querySelectorAll('.calendar-sessions time')) {
        const entry = time.parentElement;
        const inRange = dates.includes(time.dateTime);
        entry.hidden = !inRange;
        const save = entry.querySelector('[data-calendar-session]');
        if (save) save.hidden = !inRange || stale || !eventsById?.get(card.dataset.event)?.starts.includes(time.dateTime);
      }
      const selectedCount = card.querySelector('[data-matching-sessions]');
      if (selectedCount) selectedCount.textContent = dates.length + ' 个场次';
      const summary = card.querySelector('.session-details > summary');
      if (summary) summary.textContent = `查看匹配的 ${dates.length} 个场次`;
      if (visible) {
        const first = dates[0];
        visibleCards.push({card, first});
        const start = card.querySelector('[data-next-start]');
        if (start) {
          start.dateTime = first;
          start.textContent = first.slice(11, 16);
        }
        const weekday = card.querySelector('.calendar-date small');
        if (weekday) weekday.textContent = '周' + '日一二三四五六'[new Date(first.slice(0, 10) + 'T00:00:00Z').getUTCDay()];
        card.querySelector('.calendar-date span').textContent = first.slice(0, 7).replace('-', '.');
        card.querySelector('.calendar-date strong').textContent = first.slice(8, 10);
      }
    }
    const sorted = visibleCards.sort((left, right) => Date.parse(left.first) - Date.parse(right.first));
    const current = [...list.children].filter(card => !card.hidden);
    if (sorted.some(({card}, index) => card !== current[index])) {
      const focused = document.activeElement;
      list.append(...sorted.map(({card}) => card));
      if (document.activeElement !== focused && list.contains(focused)) focused.focus({preventScroll: true});
    }
    renderMonth(monthCounts, today, lastMonth);
    if (totalLine) totalLine.textContent = scheduledCities.size + ' 城 · ' + totalSessions + ' 场';
    const reversed = from > to;
    status.textContent = reversed ? '结束日期比开始日期更早。请重新选择日期。' : `找到 ${shows} 台演出，${sessions} 场 · 当地时间 UTC+8`;
    empty.hidden = shows > 0 || reversed;
    exportButton.disabled = !eventsById || exportable === 0 || reversed;
    if (sessions > exportable) status.textContent += ` · ${sessions - exportable} 场待核对`;
    const query = new URLSearchParams();
    for (const name of names) { const value = form.elements.namedItem(name).value; if (value && !(name === 'period' && value === 'upcoming')) query.set(name, value); }
    history.replaceState(null, '', `${location.pathname}${query.size ? `?${query}` : ''}${location.hash}`);
    scheduleClockRefresh(now, today);
    return today;
  }
  const escapeIcs = value => String(value).replace(/\\/g, '\\\\').replace(/\n/g, '\\n').replace(/;/g, '\\;').replace(/,/g, '\\,');
  const stamp = value => new Date(value).toISOString().replace(/[-:]/g, '').replace(/\.\d{3}Z$/, 'Z');
  const fold = line => { const result = []; let current = ''; for (const char of line) { if (new TextEncoder().encode(current + char).length > 75) { result.push(current); current = ` ${char}`; } else current += char; } result.push(current); return result.join('\r\n'); };
  function downloadIcs(selection, today, title, filename) {
    const lines = ['BEGIN:VCALENDAR', 'VERSION:2.0', 'PRODID:-//Guoyue//Official Performance Calendar//ZH', 'CALSCALE:GREGORIAN', 'METHOD:PUBLISH', `X-WR-CALNAME:${escapeIcs(title)}`];
    let count = 0;
    for (const [id, starts] of selection) {
      const event = eventsById?.get(id);
      if (!event || needsReview(event.reviewState, event.verifiedAt.slice(0, 10), today)) continue;
      for (const start of starts) {
        if (!event.starts.includes(start)) continue;
        count++;
        const highlights = event.programmeHighlights?.length ? `\n节目选摘：${event.programmeHighlights.join('、')}` : '';
        const sourceLabel = event.scheduleCheck ? '排期交叉核对' : event.sourceChannel === 'ticketing' ? '售票方公告最后核验' : '官方信息最后核验';
        let description = `${sourceLabel}：${event.verifiedAt.slice(0, 10)}。仅记录开场时间。以主办方最新公告为准。\n${event.sourceName}：${event.sourceUrl}${highlights}`;
        if (event.scheduleCheck) description += '\n' + event.scheduleCheck.name + '：' + event.scheduleCheck.url;
        const revision = event.sessionRevisions?.[start];
        const uidStart = revision?.uidStart ?? start;
        const uid = event.id + '-' + uidStart.slice(0, 16).replace(/\D/g, '') + '@taitai2025.github.io';
        lines.push('BEGIN:VEVENT', 'UID:' + uid, 'DTSTAMP:' + stamp(event.verifiedAt), 'DTSTART:' + stamp(start));
        if (revision) lines.push('SEQUENCE:' + revision.sequence);
        lines.push(`SUMMARY:${escapeIcs(event.title)}`, `LOCATION:${escapeIcs(`${event.city} · ${event.venue}`)}`, `DESCRIPTION:${escapeIcs(description)}`, `URL:${event.sourceUrl}`, 'END:VEVENT');
      }
    }
    if (!count) { status.textContent = '这次筛到的场次都还要再核对。可先查看各场的原公告。'; return; }
    lines.push('END:VCALENDAR');
    const blob = new Blob([`${lines.map(fold).join('\r\n')}\r\n`], { type: 'text/calendar;charset=utf-8' });
    const url = URL.createObjectURL(blob), a = document.createElement('a');
    a.href = url;
    a.download = filename;
    a.click();
    setTimeout(() => URL.revokeObjectURL(url), 1000);
    status.textContent = `已下载 ${count} 场。想跟进改期或新场次，可订阅日历。`;
  }
  function exportIcs() {
    const today = apply();
    if (!exportButton.disabled) downloadIcs(matches, today, '国乐演出筛选结果', `guoyue-performances-${today}.ics`);
  }
  list.addEventListener('click', event => {
    const save = event.target.closest('button[data-calendar-session]');
    if (!save) return;
    const card = save.closest('[data-event]');
    const id = card.dataset.event;
    const start = save.dataset.calendarSession;
    const today = apply();
    if (card.dataset.stale === 'true') {
      status.textContent = '这场演出需要再次核对。请打开原公告查看时间。';
      return;
    }
    if (!matches.get(id)?.includes(start)) return;
    downloadIcs(new Map([[id, [start]]]), today, '国乐演出单场日历',
      `guoyue-${id}-${start.slice(0, 16).replace(/\D/g, '')}.ics`);
  });
  document.addEventListener('visibilitychange', () => {
    if (document.hidden) stopClockRefresh();
    else apply();
  });
  window.addEventListener('pageshow', apply);
  window.addEventListener('pagehide', stopClockRefresh);
  form.hidden = false;
  exportButton.hidden = false;
  for (const card of cards) {
    const download = card.querySelector('[data-calendar-download]');
    if (!download) continue;
    download.addEventListener('click', event => {
      apply();
      if (card.dataset.stale === 'true') {
        event.preventDefault();
        status.textContent = '这台演出需要再次核对。请打开原公告查看场次。';
      }
    });
  }
  function filterChanged(event) {
    if (['from','to'].includes(event.target.name)) period.value = 'custom';
    if (event.target === period && period.value !== 'custom') firstDay.value = lastDay.value = '';
    apply();
  }
  form.addEventListener('input', filterChanged);
  form.addEventListener('change', filterChanged);
  form.addEventListener('reset', () => setTimeout(apply, 0));
  form.addEventListener('submit', event => event.preventDefault());
  exportButton.addEventListener('click', exportIcs);
  apply();
  revealSection();
  let loadingExport = false;
  async function loadExportData() {
    if (loadingExport) return;
    loadingExport = true;
    const retryHadFocus = document.activeElement === exportRetry;
    exportRetry.disabled = true;
    if (!exportRetry.hidden) exportFeedback.textContent = '正在加载日历…';
    const controller = new AbortController();
    const timeout = setTimeout(() => controller.abort(), 12000);
    try {
      const response = await fetch('/scores/events/calendar.json', {credentials: 'omit', cache: 'no-cache', signal: controller.signal});
      if (!response.ok) throw new Error('metadata unavailable');
      const data = await response.json();
      eventsById = new Map(data.events.map(event => [event.id, event]));
      apply();
      exportRetry.hidden = true;
      exportFeedback.hidden = true;
    } catch {
      eventsById = null;
      exportButton.disabled = true;
      exportRetry.hidden = false;
      exportFeedback.hidden = false;
      exportFeedback.textContent = '日历下载暂时没准备好。可以重新加载，也可以从各场演出条目下载。';
    } finally {
      clearTimeout(timeout);
      loadingExport = false;
      exportRetry.disabled = false;
      if (retryHadFocus) {
        if (!exportRetry.hidden) exportRetry.focus();
        else if (!exportButton.disabled) exportButton.focus();
        else form.elements.q.focus();
      }
    }
  }
  exportRetry.addEventListener('click', loadExportData);
  loadExportData();
})();
