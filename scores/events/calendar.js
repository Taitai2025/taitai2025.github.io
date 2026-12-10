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
      for (const start of JSON.parse(card.dataset.starts)) {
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
    let shows = 0, sessions = 0, exportable = 0;
    matches = new Map();
    const visibleCards = [];
    for (const card of cards) {
      const stale = needsReview(card.dataset.review, card.dataset.verified, today);
      card.dataset.stale = String(stale);
      const badge = card.querySelector('.calendar-check');
      const ticketing = card.dataset.sourceChannel === 'ticketing' || badge.textContent === '售票方公告已核验';
      badge.textContent = stale ? '待再次核对' : ticketing ? '售票方公告已核验' : '官方来源已核验';
      const download = card.querySelector('[data-calendar-download]');
      const reviewNote = card.querySelector('[data-calendar-review]');
      if (download) download.hidden = stale;
      if (reviewNote) reviewNote.hidden = !stale;
      const dates = JSON.parse(card.dataset.starts)
        .filter(start => Date.parse(start) > now.getTime() && start.slice(0, 10) >= from && start.slice(0, 10) <= to)
        .sort();
      const visible = dates.length && terms.every(term => keywords.get(card).includes(term)) && (!city || card.dataset.city === city) && (!kind || card.dataset.kind === kind) && (!freshness || (freshness === 'fresh' ? !stale : stale));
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
      const summary = card.querySelector('details > summary');
      if (summary) summary.textContent = `查看匹配的 ${dates.length} 个场次`;
      if (visible) {
        const first = dates[0];
        visibleCards.push({card, first});
        card.querySelector('.calendar-date span').textContent = `${first.slice(5, 7)}月`;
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
    const reversed = from > to;
    status.textContent = reversed ? '起始日期晚于结束日期，请调整日期范围。' : `找到 ${shows} 台演出，${sessions} 场 · 时间均为 UTC+8。`;
    empty.hidden = shows > 0 || reversed;
    exportButton.disabled = !eventsById || exportable === 0 || reversed;
    if (sessions > exportable) status.textContent += ` ${sessions - exportable} 场待核验，暂不导出。`;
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
        const sourceLabel = event.sourceChannel === 'ticketing' ? '售票方公告最后核验' : '官方信息最后核验';
        const description = `${sourceLabel}：${event.verifiedAt.slice(0, 10)}。仅记录开场时间。以主办方最新公告为准。\n${event.sourceName}：${event.sourceUrl}${highlights}`;
        const revision = event.sessionRevisions?.[start];
        const uidStart = revision?.uidStart ?? start;
        const uid = event.id + '-' + uidStart.slice(0, 16).replace(/\D/g, '') + '@taitai2025.github.io';
        lines.push('BEGIN:VEVENT', 'UID:' + uid, 'DTSTAMP:' + stamp(event.verifiedAt), 'DTSTART:' + stamp(start));
        if (revision) lines.push('SEQUENCE:' + revision.sequence);
        lines.push(`SUMMARY:${escapeIcs(event.title)}`, `LOCATION:${escapeIcs(`${event.city} · ${event.venue}`)}`, `DESCRIPTION:${escapeIcs(description)}`, `URL:${event.sourceUrl}`, 'END:VEVENT');
      }
    }
    if (!count) { status.textContent = '筛选结果均待复核，暂不导出。请先查看官方详情。'; return; }
    lines.push('END:VCALENDAR');
    const blob = new Blob([`${lines.map(fold).join('\r\n')}\r\n`], { type: 'text/calendar;charset=utf-8' });
    const url = URL.createObjectURL(blob), a = document.createElement('a');
    a.href = url;
    a.download = filename;
    a.click();
    setTimeout(() => URL.revokeObjectURL(url), 1000);
    status.textContent = `已导出 ${count} 个已核验场次。日历文件不会自动同步变更。`;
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
      status.textContent = '这台演出需要再次核验，暂不下载场次日历。请先查看原始公告。';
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
  for (const card of cards) {
    const download = card.querySelector('[data-calendar-download]');
    if (!download) continue;
    download.addEventListener('click', event => {
      apply();
      if (card.dataset.stale === 'true') {
        event.preventDefault();
        status.textContent = '这台演出需要再次核验，暂不下载节目日历。请先查看原始公告。';
      }
    });
  }
  form.addEventListener('input', event => { if (['from','to'].includes(event.target.name)) form.elements.period.value = 'custom'; apply(); });
  form.addEventListener('change', apply);
  form.addEventListener('reset', () => setTimeout(apply, 0));
  form.addEventListener('submit', event => event.preventDefault());
  exportButton.addEventListener('click', exportIcs);
  apply();
  let loadingExport = false;
  async function loadExportData() {
    if (loadingExport) return;
    loadingExport = true;
    const retryHadFocus = document.activeElement === exportRetry;
    exportRetry.disabled = true;
    if (!exportRetry.hidden) exportFeedback.textContent = '正在重新读取日历数据。';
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
      exportFeedback.textContent = '暂时无法读取筛选及单场导出所需的数据。可重试，或使用节目卡片上的日历下载。';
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
