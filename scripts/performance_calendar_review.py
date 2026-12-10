#!/usr/bin/env python3
"""Report upcoming calendar verification work. Offline and read-only by default.

This queue is maintenance advice, not new verification. It never changes event
facts, review states, timestamps, source hashes, or published calendar files.
"""
from __future__ import annotations
import argparse
from datetime import datetime, timedelta, time
from hashlib import sha256
from html import escape
import json
from pathlib import Path
import sys
sys.dont_write_bytecode = True
import performance_calendar as calendar


def timestamp(value):
    dt = datetime.fromisoformat(value)
    if dt.tzinfo is None or dt.utcoffset() is None:
        raise ValueError('An explicit UTC offset is required for --as-of')
    return dt.astimezone(calendar.TZ)


def expiry_for(event):
    """First Beijing midnight at which the existing >14-day rule is stale."""
    verified_day = timestamp(event['verifiedAt']).date()
    expiry_day = verified_day + timedelta(days=15)
    return datetime.combine(expiry_day, time.min, calendar.TZ)


def make_report(data, sources, as_of, lookahead_days=7):
    if not 1 <= lookahead_days <= 31:
        raise ValueError('Review window must be between 1 and 31 days')
    now = timestamp(as_of)
    horizon = now + timedelta(days=lookahead_days)
    descriptors = {row['id']: row for row in sources}
    if len(descriptors) != len(sources):
        raise ValueError('Duplicate source identifier')
    attempts = {row['id']: row for row in data.get('sources', [])}
    queue = []
    totals = {'upcomingProductions': 0, 'upcomingSessions': 0,
              'manualUpcomingProductions': 0, 'currentlyNeedsReview': 0,
              'expiresWithinWindow': 0, 'manualExpiresWithinWindow': 0}
    seen = set()
    for event in data['events']:
        if event['id'] in seen:
            raise ValueError('Duplicate event identifier')
        seen.add(event['id'])
        source = descriptors[event['sourceId']]
        starts = sorted(timestamp(start) for start in event['starts'] if timestamp(start) > now)
        if not starts:
            continue
        totals['upcomingProductions'] += 1
        totals['upcomingSessions'] += len(starts)
        manual = source['mode'] == 'manual'
        totals['manualUpcomingProductions'] += int(manual)
        expiry = expiry_for(event)
        stale = calendar.needs_review(event, now.date())
        affected = starts if stale else [start for start in starts if start >= expiry]
        expiring = not stale and expiry <= horizon and bool(affected)
        if not stale and not expiring:
            continue
        if stale:
            reason = 'source-needs-review' if event['reviewState'] != 'source-verified' else 'verification-expired'
            totals['currentlyNeedsReview'] += 1
        else:
            reason = 'expires-before-next-review-window'
            totals['expiresWithinWindow'] += 1
            totals['manualExpiresWithinWindow'] += int(manual)
        report = attempts.get(source['id'], {})
        queue.append({
            'eventId': event['id'], 'title': event['title'], 'city': event['city'],
            'venue': event['venue'], 'sourceId': source['id'],
            'sourceMode': source['mode'], 'sourceChannel': event.get('sourceChannel', 'organizer'),
            'sourceName': event['sourceName'], 'sourceUrl': event['sourceUrl'],
            'sourceEntry': event.get('sourceEntry', ''),
            'verifiedAt': event['verifiedAt'], 'reviewState': event['reviewState'],
            'expiresAt': expiry.isoformat(timespec='seconds'),
            'lastFreshLocalDate': (expiry.date() - timedelta(days=1)).isoformat(),
            'nextStart': starts[0].isoformat(timespec='minutes'),
            'firstAffectedStart': affected[0].isoformat(timespec='minutes'),
            'affectedStarts': [start.isoformat(timespec='minutes') for start in affected],
            'reason': reason, 'urgentWithinWindow': affected[0] <= horizon,
            'sourceRunState': report.get('state', 'not-run'),
            'latestReadErrors': report.get('errors', []),
            'action': ('人工打开该场原公告，核对日期、场馆与节目，再提交真实核验记录'
                       if manual else '检查来源复核结果；若仍失败或出现变更，人工核对原公告'),
        })
    queue.sort(key=lambda row: (not row['urgentWithinWindow'], row['firstAffectedStart'], row['expiresAt'], row['eventId']))
    return {'schemaVersion': 1, 'asOf': now.isoformat(timespec='seconds'),
            'lookaheadDays': lookahead_days, 'reviewWindowEndsAt': horizon.isoformat(timespec='seconds'),
            'snapshotRefreshAttemptAt': data.get('lastRefreshAttemptAt'),
            'meaning': 'Maintenance queue only; no source was read or verification renewed.',
            'counts': {**totals, 'queuedProductions': len(queue),
                       'queuedSessions': sum(len(row['affectedStarts']) for row in queue)},
            'queue': queue}


def cell(value):
    text = escape(str(value), quote=False).replace('\n', ' ').replace('\r', ' ')
    for char in ('\\', '|', '`', '*', '_', '[', ']'):
        text = text.replace(char, '\\' + char)
    return text


def markdown(report):
    counts = report['counts']
    lines = ['## 演出日历复核队列', '',
        f"北京时间 {report['asOf']}。本表列出未来 {report['lookaheadDays']} 天需要留意的演出。",
        '请按下列日期打开原公告，核对后再更新演出记录。', '',
        f"未来 {counts['upcomingProductions']} 台 / {counts['upcomingSessions']} 场，其中 {counts['manualUpcomingProductions']} 台需人工维护。",
        f"当前待复核 {counts['currentlyNeedsReview']} 台；未来窗口内另有 {counts['expiresWithinWindow']} 台将在开演前过期，其中 {counts['manualExpiresWithinWindow']} 台为人工来源。", '']
    if not report['queue']:
        lines += ['本次窗口内没有需要处理的条目。之后的节目仍应随每周更新继续检查。', '']
        return '\n'.join(lines)
    lines += ['| 城市 · 演出 | 最早受影响场次（UTC+8） | 状态 / 核验截止 | 来源与操作 |',
              '|---|---|---|---|']
    labels = {'source-needs-review': '来源有变化或读取失败',
              'verification-expired': '已超过 14 天未成功复核',
              'expires-before-next-review-window': '本次窗口内即将过期'}
    for row in report['queue']:
        level = '售票方公告' if row['sourceChannel'] == 'ticketing' else '官方公告'
        mode = '人工维护' if row['sourceMode'] == 'manual' else '自动来源需复查'
        title = cell(row['city'] + ' · ' + row['title'])
        target = row['sourceUrl'].replace('<', '%3C').replace('>', '%3E')
        source = f"{level} · {mode} [打开原公告](<{target}>)"
        if row['sourceEntry']:
            source += '；页内节目：' + cell(row['sourceEntry'])
        lines.append(f"| {title} | {row['firstAffectedStart'][:16].replace('T',' ')} · {len(row['affectedStarts'])} 场 | {labels[row['reason']]}；最后有效日 {row['lastFreshLocalDate']} | {source} |")
    lines += ['', '请逐场打开原公告，核对日期、开场时间、城市、场馆和节目。还没有确认的场次请保留待核对状态。',
              '核对后，把原公告证据和新数据放在同一次更新里。页面发布后，符合条件的场次会恢复日历下载。操作步骤见 scores/events/REVIEW_GUIDE.md。', '']
    return '\n'.join(lines)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--data', type=Path, default=calendar.AREA/'data.json')
    parser.add_argument('--sources', type=Path, default=calendar.AREA/'sources.json')
    parser.add_argument('--as-of', help='Timezone-aware ISO timestamp; defaults to the current time')
    parser.add_argument('--lookahead-days', type=int, default=7)
    parser.add_argument('--json', type=Path, dest='json_output')
    parser.add_argument('--markdown', type=Path, dest='markdown_output')
    args = parser.parse_args(argv)
    inputs = {args.data.resolve(), args.sources.resolve()}
    outputs = [path.resolve() for path in (args.json_output, args.markdown_output) if path]
    if any(path in inputs for path in outputs) or len(outputs) != len(set(outputs)):
        parser.error('Report outputs must be distinct and must not replace input data')
    try:
        data = calendar.read_json(args.data); sources = calendar.read_json(args.sources)['sources']
        calendar.validate(data, sources)
        report = make_report(data, sources, args.as_of or datetime.now(calendar.TZ).isoformat(timespec='seconds'), args.lookahead_days)
    except (ValueError, AssertionError, KeyError) as error:
        parser.error(str(error))
    report['inputSha256'] = {'data': sha256(args.data.read_bytes()).hexdigest(), 'sources': sha256(args.sources.read_bytes()).hexdigest()}
    if args.json_output:
        calendar.write_json(args.json_output, report)
    rendered = markdown(report)
    if args.markdown_output:
        args.markdown_output.parent.mkdir(parents=True, exist_ok=True)
        args.markdown_output.write_text(rendered, encoding='utf-8', newline='\n')
    if not args.json_output and not args.markdown_output:
        print(rendered, end='')
    else:
        print(f"Calendar review queue: {report['counts']['queuedProductions']} productions; no source verification changed.")
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
