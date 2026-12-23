"""Build the campus concert finder and its iCalendar subscriptions."""

from datetime import date, datetime, timezone
from hashlib import sha256
from html import escape
import re

from performance_calendar import fold_ical, ical_escape


ROUTE = '/scores/campus-events/'
HOST = 'taitai2025.github.io'
CALENDAR = ROUTE + 'calendar.ics'


def ensemble_feed(slug):
    return ROUTE + 'ics/' + slug + '.ics'


def event_date(event):
    return date.fromisoformat(event['date']).isoformat() if event['date'] else ''


def dated_events(records):
    return sorted(((slug, record['profile'], event)
                   for slug, record in records.items() for event in record['events'] if event['date']),
                  key=lambda row: (event_date(row[2]), row[2]['time'] or '', row[2]['id']))


def event_calendar(rows, title):
    lines = ['BEGIN:VCALENDAR', 'VERSION:2.0', 'CALSCALE:GREGORIAN',
             'PRODID:-//Guoyue Together//Campus Concert Calendar//ZH', 'X-WR-CALNAME:' + ical_escape(title)]
    status = {'scheduled': 'CONFIRMED', 'completed': 'CONFIRMED', 'cancelled': 'CANCELLED', 'postponed': 'CANCELLED'}
    for slug, profile, event in rows:
        day, clock, offset = event_date(event), event['time'], event.get('utcOffset')
        label = event['title']
        state = event['status']
        note = ['演出信息以原公告为准。']
        if offset:
            start = datetime.fromisoformat(f'{day}T{clock}{offset}').astimezone(timezone.utc)
            start_line = 'DTSTART:' + start.strftime('%Y%m%dT%H%M%SZ')
        else:
            start_line = 'DTSTART;VALUE=DATE:' + day.replace('-', '')
            note.append(f'原公告当地时间 {clock}，时区待核。' if clock else '开场时间待公布。')
        if state in {'cancelled', 'postponed'}:
            label = ('已取消 · ' if state == 'cancelled' else '已延期 · ') + label
            note.append('本条保留原公告日期。')
        if event['programme']:
            note.append('节目：' + '、'.join(work['title'] for work in event['programme']))
        event_page = f'https://{HOST}/scores/orchestras/{slug}/#{event["id"]}'
        dates = [profile['updatedOn']] + [link['publishedOn'] for link in event['sourceLinks'] if link.get('publishedOn')]
        stamp = max(date.fromisoformat(day) for day in dates).strftime('%Y%m%dT000000Z')
        note.append('乐团：' + profile['name'])
        if event['sourceLinks']:
            note.append('公开来源：' + event['sourceLinks'][0]['url'])
        if event.get('sourceNote'):
            note.append(event['sourceNote'])
        note.append('乐团档案：' + event_page)
        description = '\n'.join(note).replace('\r', '')
        lines.extend(('BEGIN:VEVENT', 'UID:' + event['id'] + '@' + HOST,
                      'DTSTAMP:' + stamp, start_line, 'TRANSP:TRANSPARENT',
                      'STATUS:' + status[state], 'SUMMARY:' + ical_escape(label.replace('\r', '').replace('\n', ' ')),
                      'LOCATION:' + ical_escape((event['city'] + ' · ' + event['venue']).replace('\r', '').replace('\n', ' ')),
                      'DESCRIPTION:' + ical_escape(description), 'URL:' + event_page, 'END:VEVENT'))
    return '\r\n'.join(fold_ical(line) for line in [*lines, 'END:VCALENDAR']) + '\r\n'


def write_feeds(root, records):
    rows = dated_events(records)
    feeds = {}
    if rows:
        feeds[CALENDAR] = event_calendar(rows, '国乐同台 · 各校演出')
    for slug, record in records.items():
        group = [row for row in rows if row[0] == slug]
        if group:
            feeds[ensemble_feed(slug)] = event_calendar(group, record['profile']['name'])
    folder = root / ROUTE.strip('/')
    for relative, body in feeds.items():
        path = root / relative.lstrip('/')
        path.parent.mkdir(exist_ok=True, parents=True)
        path.write_bytes(body.encode('utf-8'))
    expected = {root / route.lstrip('/') for route in feeds}
    for stale in [folder / 'calendar.ics', *(folder / 'ics').glob('*.ics')]:
        if stale.is_file() and stale not in expected:
            stale.unlink()
    return feeds


def asset_url(root):
    name = ROUTE + 'campus-events.js'
    return name + '?v=' + sha256((root / name.lstrip('/')).read_bytes()).hexdigest()[:12]


def announced(records, time_html, archive=()):
    """Published calendar entries and programme-only records have separate feeds."""
    e = escape
    dated_slugs = {slug for slug, _, _ in dated_events(records)}
    options = ''.join(f'<option value="{slug}" data-feed="{ensemble_feed(slug) if slug in dated_slugs else ""}">{e(record["profile"]["name"])}</option>'
                      for slug, record in records.items())
    form = f'''<form class="calendar-filters" role="search" aria-label="查找校园演出" data-campus-filter hidden>
    <label>搜索<input type="search" name="q" maxlength="120" placeholder="学校、场地、演出或曲目"></label>
    <label>学校乐团<select name="orchestra"><option value="" data-feed="{CALENDAR if dated_slugs else ""}">全部乐团</option>{options}</select></label>
    <label class="campus-history"><input type="checkbox" name="archive" checked> 包含往期</label>
    <button type="reset">清除筛选</button>
    </form>'''
    feed = ''
    if dated_slugs:
        feed = (f'<div data-campus-feed><a data-campus-subscribe href="webcal://{HOST}{CALENDAR}">订阅各校日历</a>'
                f'<a data-campus-download href="{CALENDAR}" download>下载 iCal 文件 ↓</a></div>')
    rows = []
    def append(slug, title, detail, printed, day, state, works, venue='', original='', anchor='', search_context=''):
        profile = records[slug]['profile']
        name = profile['name']
        labels = [name, profile['university'], *profile.get('aliases', []), title, venue, *works, search_context]
        terms = e(' '.join(labels))
        excerpt = ''
        if works:
            excerpt = '<p class="campus-excerpt">曲目　' + e('、'.join(works[:5])) + (' 等' if len(works) > 5 else '') + '</p>'
        if venue:
            venue = f'<span>{e(venue)}</span>'
        src = ''
        if original and original != detail:
            src = f'<a href="{e(original)}" class="campus-original" target="_blank" rel="noopener noreferrer">原公告 ↗</a>'
        group = f'/scores/orchestras/{slug}/'
        row_id = f' id="{e(anchor)}"' if anchor else ''
        label = '演出公告' if state == 'scheduled' else ('节目存档' if state == 'programme' else '活动记录')
        markup = (f'<article class="campus-bill"{row_id} data-campus-event="{slug}" data-campus-date="{e(day)}" '
                  f'data-state="{state}" data-terms="{terms}">'
                  f'<div class="campus-when">{printed}<small>{label}</small></div>'
                  f'<div><h3><a href="{e(detail)}">{e(title)}</a></h3>'
                  f'<p class="campus-stage"><a href="{group}">{e(name)}</a>{venue}</p>{excerpt}</div>'
                  f'<div class="campus-links"><a href="{e(detail)}">查看记录 →</a>{src}</div></article>')
        # Unknown month/day stay unknown in the visible label and are never added to iCal.
        date_key = day or printed
        digits = re.findall(r'\d+', date_key)[:3]
        sort_key = tuple(int(part) for part in digits) if digits else (0,)
        rows.append((sort_key, markup))
    for slug, record in records.items():
        for event in record['events']:
            if event['status'] not in {'scheduled', 'completed'}:
                continue
            stamp = event_date(event)
            if offset := event.get('utcOffset'):
                stamp += 'T' + event['time'] + offset
            detail = f'/scores/orchestras/{slug}/#{event["id"]}'
            append(slug, event['title'], detail, time_html(event), stamp, event['status'],
                   [work['title'] for work in event['programme']], ' · '.join(filter(None, [event['city'], event['venue']])),
                   event['sourceLinks'][0]['url'] if event['sourceLinks'] else '', event['id'],
                   ' '.join([event.get('description', ''), *(link['label'] for link in event['sourceLinks'])]))
    for item in archive:
        slug = item['orchestra']
        if slug not in records:
            continue
        url = (f'/scores/orchestras/{slug}/#{item["detailAnchor"]}' if item.get('detailAnchor')
               else item['source'])
        append(slug, item['event'], url, e(item['date'] or item['dateLabel']), item['date'], 'programme',
               [song['title'] for song in item['items']], original=item['source'] if url != item['source'] else '')
    rows.sort(key=lambda row: row[0], reverse=True)
    return (f'<section class="shell campus-event-finder" aria-labelledby="announced-campus-events" data-campus-finder>'
            f'<h2 class="sr-only" id="announced-campus-events">各校演出公告与往期记录</h2>{form}'
            f'<div class="campus-choices"><p class="meta" data-campus-status role="status" aria-live="polite">共 {len(rows)} 项记录</p>{feed}</div>'
            '<p class="meta" data-campus-feed-note>日历收录已公布日期的场次和往期记录。开场时间或时区未定的场次按全天显示。</p>'
            '<div class="campus-run">' + ''.join(markup for _, markup in rows) + '</div></section>')
