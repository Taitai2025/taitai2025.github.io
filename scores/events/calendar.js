/* Official metadata only. Browser clock controls date filters; no location tracking. */
(() => {
  'use strict';
  const form = document.querySelector('#event-filters');
  if (!form) return;
  const cards = [...document.querySelectorAll('[data-event]')];
  const status = document.querySelector('#event-status');
  const empty = document.querySelector('#event-empty');
  const exportButton = document.querySelector('#export-filtered');
  const today = new Intl.DateTimeFormat('en-CA', { timeZone: 'Asia/Shanghai', year: 'numeric', month: '2-digit', day: '2-digit' }).format(new Date());
  const iso = date => date.toISOString().slice(0, 10);
  const add = (d, days) => { const x = new Date(`${d}T00:00:00Z`); x.setUTCDate(x.getUTCDate() + days); return iso(x); };
  const dayDiff = d => Math.floor((Date.parse(`${today}T00:00:00Z`) - Date.parse(`${d}T00:00:00Z`)) / 86400000);
  const names = ['q', 'city', 'period', 'from', 'to', 'kind', 'freshness'];
  let matches = new Map(), metadata = null;
  const parameters = new URLSearchParams(location.search);
  for (const name of names) {
    const control = form.elements.namedItem(name), value = parameters.get(name);
    if (value && value.length <= 120 && (control.tagName !== 'SELECT' || [...control.options].some(o => o.value === value))) control.value = value;
  }
  function interval() {
    const period = form.elements.period.value;
    let from = today, to = '9999-12-31';
    if (/^\d+$/.test(period)) to = add(today, Number(period) - 1);
    if (period === 'month') { from = `${today.slice(0, 7)}-01`; to = iso(new Date(Date.UTC(Number(today.slice(0, 4)), Number(today.slice(5, 7)), 0))); }
    if (period === 'next') { const d = new Date(`${today}T00:00:00Z`); from = iso(new Date(Date.UTC(d.getUTCFullYear(), d.getUTCMonth() + 1, 1))); to = iso(new Date(Date.UTC(d.getUTCFullYear(), d.getUTCMonth() + 2, 0))); }
    if (period === 'custom') { from = form.elements.from.value || today; to = form.elements.to.value || '9999-12-31'; }
    return [from < today ? today : from, to];
  }
  function apply() {
    const q = form.elements.q.value.trim().toLocaleLowerCase(), city = form.elements.city.value, kind = form.elements.kind.value, freshness = form.elements.freshness.value;
    const [from, to] = interval();
    let shows = 0, sessions = 0; matches = new Map();
    for (const card of cards) {
      const stale = card.dataset.review !== 'source-verified' || dayDiff(card.dataset.verified) > 14;
      card.dataset.stale = String(stale);
      card.querySelector('.calendar-check').textContent = stale ? '待再次核对' : '官方来源已核验';
      const dates = JSON.parse(card.dataset.starts).filter(s => s.slice(0, 10) >= from && s.slice(0, 10) <= to);
      const visible = dates.length && (!q || card.dataset.search.toLocaleLowerCase().includes(q)) && (!city || card.dataset.city === city) && (!kind || card.dataset.kind === kind) && (!freshness || (freshness === 'fresh' ? !stale : stale));
      card.hidden = !visible;
      if (visible) { shows++; sessions += dates.length; matches.set(card.dataset.event, dates); }
      for (const time of card.querySelectorAll('.calendar-sessions time')) time.parentElement.hidden = !dates.includes(time.dateTime);
      const summary = card.querySelector('details > summary');
      if (summary) summary.textContent = `查看匹配的 ${dates.length} 个场次`;
      if (visible) { const first = dates[0]; card.querySelector('.calendar-date span').textContent = `${first.slice(5, 7)}月`; card.querySelector('.calendar-date strong').textContent = first.slice(8, 10); }
    }
    const reversed = from > to;
    status.textContent = reversed ? '起始日期晚于结束日期，请调整日期范围。' : `找到 ${shows} 台演出，${sessions} 场 · 时间均为 UTC+8。`;
    empty.hidden = shows > 0 || reversed;
    exportButton.disabled = !metadata || shows === 0 || reversed;
    const query = new URLSearchParams();
    for (const name of names) { const value = form.elements.namedItem(name).value; if (value && !(name === 'period' && value === 'upcoming')) query.set(name, value); }
    history.replaceState(null, '', `${location.pathname}${query.size ? `?${query}` : ''}${location.hash}`);
  }
  const escapeIcs = value => String(value).replace(/\\/g, '\\\\').replace(/\n/g, '\\n').replace(/;/g, '\\;').replace(/,/g, '\\,');
  const stamp = value => new Date(value).toISOString().replace(/[-:]/g, '').replace(/\.\d{3}Z$/, 'Z');
  const fold = line => { const result = []; let current = ''; for (const char of line) { if (new TextEncoder().encode(current + char).length > 75) { result.push(current); current = ` ${char}`; } else current += char; } result.push(current); return result.join('\r\n'); };
  function exportIcs() {
    if (!metadata) return;
    const lines = ['BEGIN:VCALENDAR', 'VERSION:2.0', 'PRODID:-//Guoyue//Official Performance Calendar//ZH', 'CALSCALE:GREGORIAN', 'METHOD:PUBLISH', 'X-WR-CALNAME:国乐演出筛选结果'];
    let count = 0;
    for (const event of metadata.events) {
      if (event.reviewState !== 'source-verified') continue;
      for (const start of matches.get(event.id) || []) {
        count++;
        const highlights = event.programmeHighlights?.length ? `\n节目选摘：${event.programmeHighlights.join('、')}` : '';
        const description = `官方信息核验：${event.verifiedAt.slice(0, 10)}。仅记录开场时间。以主办方最新公告为准。\n${event.sourceName}：${event.sourceUrl}${highlights}`;
        lines.push('BEGIN:VEVENT', `UID:${event.id}-${start.slice(0, 16).replace(/\D/g, '')}@taitai2025.github.io`, `DTSTAMP:${stamp(event.verifiedAt)}`, `DTSTART:${stamp(start)}`, `SUMMARY:${escapeIcs(event.title)}`, `LOCATION:${escapeIcs(`${event.city} · ${event.venue}`)}`, `DESCRIPTION:${escapeIcs(description)}`, `URL:${event.sourceUrl}`, 'END:VEVENT');
      }
    }
    if (!count) { status.textContent = '筛选结果均待复核，暂不导出。请先查看官方详情。'; return; }
    lines.push('END:VCALENDAR');
    const blob = new Blob([`${lines.map(fold).join('\r\n')}\r\n`], { type: 'text/calendar;charset=utf-8' });
    const url = URL.createObjectURL(blob), a = document.createElement('a');
    a.href = url; a.download = `guoyue-performances-${today}.ics`; a.click(); setTimeout(() => URL.revokeObjectURL(url), 1000);
    status.textContent = `已导出 ${count} 个已核验场次。日历文件不会自动同步变更。`;
  }
  form.hidden = false;
  form.addEventListener('input', event => { if (['from','to'].includes(event.target.name)) form.elements.period.value = 'custom'; apply(); });
  form.addEventListener('change', apply);
  form.addEventListener('reset', () => setTimeout(apply, 0));
  form.addEventListener('submit', event => event.preventDefault());
  exportButton.addEventListener('click', exportIcs);
  apply();
  fetch('/scores/events/calendar.json', { credentials: 'omit', cache: 'no-cache' }).then(r => { if (!r.ok) throw new Error('metadata unavailable'); return r.json(); }).then(data => { metadata = data; apply(); }).catch(() => { exportButton.disabled = true; exportButton.title = '筛选导出暂不可用；可使用卡片上的单场日历文件。'; });
})();
