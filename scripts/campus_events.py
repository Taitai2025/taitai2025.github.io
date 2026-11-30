"""Build the campus concert finder and its iCalendar subscriptions."""

from datetime import date, datetime, timezone
from hashlib import sha256
from html import escape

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


def announced(records, time_html):
    e = escape
    scheduled = sorted(((slug, record['profile'], event)
                        for slug, record in records.items() for event in record['events'] if event['status'] == 'scheduled'),
                       key=lambda row: (event_date(row[2]) or '9999', row[2]['time'] or '', row[2]['id']))
    dated_slugs = {slug for slug, _, _ in dated_events(records)}
    options = ''.join(f'<option value="{slug}" data-feed="{ensemble_feed(slug) if slug in dated_slugs else ""}">{e(record["profile"]["name"])}</option>'
                      for slug, record in records.items())
    form = f'''<form class="campus-event-filter" data-campus-filter hidden>
    <label>学校乐团<select name="orchestra"><option value="" data-feed="{CALENDAR if dated_slugs else ""}">全部乐团</option>{options}</select></label>
    <label class="campus-event-expand"><input type="checkbox" name="archive"> 显示往期公告</label>
    </form>'''
    feed = ''
    if dated_slugs:
        feed = (f'<div class="hero-actions" data-campus-feed><a class="button" data-campus-subscribe href="webcal://{HOST}{CALENDAR}">订阅各校日历</a>'
                f'<a class="button" data-campus-download href="{CALENDAR}" download>下载 iCal 文件</a></div>'
                '<p class="meta" data-campus-feed-note>日历含已公布日期的场次及往期记录。开场待定或时区待核的场次以全天条目显示。</p>')
    cards = []
    for slug, profile, event in scheduled:
        detail = f'/scores/orchestras/{slug}/#{event["id"]}'
        original = event['sourceLinks'][0]['url']
        stamp = event_date(event)
        if offset := event.get('utcOffset'):
            stamp += 'T' + event['time'] + offset
        titles = '、'.join(work['title'] for work in event['programme'][:4])
        programme = f'<p>节目选摘 · {e(titles)}</p>' if titles else '<p class="meta">曲目待公布</p>'
        cards.append(f'''<article class="campus-event-card" data-campus-event="{slug}" data-campus-date="{stamp}">
        <p class="meta">{time_html(event)} · {e(event['city'])}</p><h3><a href="{detail}">{e(event['title'])}</a></h3>
        <p>{e(profile['name'])} · {e(event['venue'])}</p>{programme}
        <a href="{e(original)}">原公告</a></article>''')
    empty = '<p>目前尚无已收录的演出公告。已有资料可在下方乐团档案查看。</p>' if not scheduled else ''
    return (f'<section class="shell campus-event-finder" aria-labelledby="announced-campus-events" data-campus-finder>'
            f'<h2 id="announced-campus-events">各校演出公告</h2>{form}{feed}'
            '<p class="meta" data-campus-status role="status" aria-live="polite"></p>'
            f'<div class="campus-event-grid">{"".join(cards)}</div>{empty}</section>')
