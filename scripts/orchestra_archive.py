"""Generate source-backed activity, programme and photo archives for orchestras.

Dates retain their actual precision; a report's publication date never becomes
an event date. Every event, programme and photograph resolves to named evidence.
"""
from datetime import date
from html import escape
import json
from pathlib import Path
import re
from urllib.parse import urlparse, parse_qs

ROOT = Path(__file__).resolve().parent.parent
BASE = '/scores/orchestras/'


def esc(value):
    return escape(str(value), quote=True)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def route(slug, event_id=None):
    return BASE + slug + '/' + ('events/' + event_id + '/' if event_id else '')


def safe_link(url):
    require(isinstance(url, str) and url.strip() == url, 'Invalid archive URL')
    p = urlparse(url)
    require(not p.username and not p.password and not p.port, 'Unexpected URL authority')
    require(not any(key.lower() in {'token', 'key', 'ticket', 'access_token', 'auth'} for key in parse_qs(p.query)), 'Session-bearing archive URL')
    if not p.scheme:
        require(url.startswith(('/scores/orchestras/', '/assets/documents/', '/assets/images/music/', '/#')) and not url.startswith('//'), 'Invalid local archive link')
        require('..' not in p.path.split('/'), 'Archive path traversal')
    else:
        host = p.hostname or ''
        require(p.scheme == 'https' and (host.endswith('.ustc.edu.cn') or host in {'ustc.edu.cn', 'www.ustcif.org.cn', 'www.bilibili.com', 'space.bilibili.com', 'mp.weixin.qq.com', 'taitai2025.github.io'}), 'Unreviewed archive host: ' + host)
        require(not (host == 'mp.weixin.qq.com' and not p.path.startswith('/s/')), 'Only public article links are allowed')
    return url


def anchor(url, text, cls=''):
    safe_link(url)
    external = ' target="_blank" rel="noopener noreferrer"' if url.startswith('https://') else ''
    return f'<a href="{esc(url)}" class="{esc(cls)}"{external}>{esc(text)}</a>'


def load_archive(slug, check_assets=True):
    path = ROOT / 'scores/orchestras' / slug / 'archive.json'
    if not path.exists():
        return None
    data = json.loads(path.read_text(encoding='utf-8'))
    require(data.get('schemaVersion') == 1 and data.get('orchestraSlug') == slug, 'Invalid orchestra archive identity')
    require(bool(re.fullmatch(r'\d{4}-\d{2}-\d{2}', data.get('updatedAt', ''))), 'Missing archive review date')
    date.fromisoformat(data['updatedAt'])
    for key in ('sources', 'events', 'photos', 'history'):
        require(isinstance(data.get(key), list) and data[key], 'Empty archive collection: ' + key)
    maps = {}
    for key in ('sources', 'events', 'photos'):
        ids = [x.get('id') for x in data[key]]
        require(all(isinstance(i, str) and re.fullmatch(r'[a-z0-9]+(?:-[a-z0-9]+)*', i) for i in ids), 'Invalid archive IDs: ' + key)
        require(len(ids) == len(set(ids)), 'Duplicate archive IDs: ' + key)
        maps[key] = {x['id']: x for x in data[key]}
    sources, events, photos = (maps[k] for k in ('sources', 'events', 'photos'))
    def refs(ids, label):
        require(isinstance(ids, list) and ids and all(x in sources for x in ids), 'Missing evidence: ' + label)
    pdf_pages = {}
    for source in sources.values():
        require(source.get('title') and source.get('kind'), 'Unnamed archive evidence')
        safe_link(source['url'])
        parsed = urlparse(source['url'])
        if check_assets and (not parsed.scheme or parsed.hostname == 'taitai2025.github.io') and parsed.path.startswith('/assets/'):
            local = ROOT / parsed.path.lstrip('/')
            require(local.is_file(), 'Missing archive source: ' + parsed.path)
            if local.suffix.lower() == '.pdf':
                if local not in pdf_pages:
                    from pypdf import PdfReader
                    pdf_pages[local] = len(PdfReader(local).pages)
                if parsed.fragment:
                    require(bool(re.fullmatch(r'page=[1-9][0-9]*', parsed.fragment)), 'Invalid PDF evidence selector')
                    require(int(parsed.fragment[5:]) <= pdf_pages[local], 'PDF evidence page is out of range: ' + source['url'])
    for event in events.values():
        require(event.get('title') and event.get('dateLabel') and event.get('category') and event.get('summary'), 'Incomplete event: ' + event['id'])
        require(isinstance(event.get('year'), int) and 2002 <= event['year'] <= 2026, 'Invalid event year')
        if event.get('years'):
            require(isinstance(event['years'], list) and event['year'] in event['years'] and all(isinstance(y, int) and 2002 <= y <= 2026 for y in event['years']), 'Invalid event year range')
        require(event.get('date') is None or re.fullmatch(r'\d{4}-\d{2}-\d{2}', event['date']), 'Event date must retain exact precision')
        if event.get('date'):
            date.fromisoformat(event['date'])
            require(str(event['year']) == event['date'][:4], 'Event date/year conflict: ' + event['id'])
        refs(event.get('sourceIds'), event['id'])
        require(all(i in photos for i in event.get('photoIds', [])), 'Unknown event image')
        for photo_id in event.get('photoIds', []):
            require(event['id'] in photos[photo_id]['eventIds'], 'One-sided photo association')
        for link in event.get('links', []):
            safe_link(link['url'])
            require(link.get('label'), 'Unnamed event link')
        programme = event.get('programme')
        if programme:
            require(programme.get('status') in {'complete', 'selection', 'mentioned'}, 'Unknown programme completeness')
            require(programme.get('label') and programme.get('items'), 'Empty programme')
            refs(programme.get('sourceIds'), 'programme ' + event['id'])
            for song in programme['items']:
                require(song.get('title') and isinstance(song['title'], str), 'Unnamed programme item')
                if song.get('url'):
                    safe_link(song['url'])
                if song.get('sourceIds'):
                    refs(song['sourceIds'], song['title'])
    seen_assets = set()
    for photo in photos.values():
        require(bool(re.fullmatch(r'/assets/images/music/[a-z0-9-]+\.webp', photo.get('src', ''))), 'Invalid archive image path')
        require(photo['src'] not in seen_assets, 'Duplicate archive image asset')
        seen_assets.add(photo['src'])
        require(all(isinstance(photo.get(k), int) and photo[k] > 0 for k in ('width', 'height')), 'Missing image dimensions')
        require(all(photo.get(k) for k in ('caption', 'alt', 'dateLabel', 'sourceLocation')), 'Incomplete image attribution')
        require(photo.get('kind') in {'photo', 'poster', 'programme'}, 'Unknown image kind')
        require(photo.get('eventIds') and all(x in events for x in photo['eventIds']), 'Photo without a documented event')
        require(all(photo['id'] in events[x].get('photoIds', []) for x in photo['eventIds']), 'One-sided event association')
        refs(photo.get('sourceIds'), photo['id'])
        if check_assets:
            require((ROOT / photo['src'].lstrip('/')).is_file(), 'Missing archive image ' + photo['src'])
    for record in data['history']:
        require(isinstance(record.get('year'), int) and record.get('title'), 'Invalid history entry')
        refs(record.get('sourceIds'), record['title'])
        require(all(x in events for x in record.get('eventIds', [])), 'History points to an unknown event')
    data['_sources'], data['_events'], data['_photos'] = sources, events, photos
    return data


def source_links(data, ids, cls='archive-source-links'):
    links = []
    for sid in dict.fromkeys(ids):
        source = data['_sources'][sid]
        links.append(anchor(source['url'], source.get('shortTitle') or source['title']))
    return f'<div class="{cls}">' + ''.join(links) + '</div>'


def image_html(photo, eager=False):
    loading = 'loading="eager" fetchpriority="high"' if eager else 'loading="lazy"'
    return f'<img src="{esc(photo["src"])}" alt="{esc(photo["alt"])}" width="{photo["width"]}" height="{photo["height"]}" {loading} decoding="async">'


def event_photo(data, event):
    candidates = [data['_photos'][p] for p in event.get('photoIds', [])]
    return next((p for p in candidates if p['kind'] == 'photo'), candidates[0] if candidates else None)


def stats_html(data):
    programme_count = sum(bool(x.get('programme')) for x in data['events'])
    return f'''<div class="archive-stat-strip" aria-label="已整理档案"><span><strong>{len(data['events'])}</strong> 项活动记录</span><span><strong>{len(data['photos'])}</strong> 幅活动影像与海报</span><span><strong>{programme_count}</strong> 份曲目记录</span><a href="#archive-sources">查看整理依据</a></div>'''


def history_html(data):
    groups = []
    for start, end, label in ((2002, 2009, '起步与相聚'), (2010, 2019, '一场场专场，留下自己的声音'), (2020, 2026, '新的舞台，也有新的伙伴')):
        records = []
        for record in sorted(data['history'], key=lambda x: x['year']):
            if not start <= record['year'] <= end:
                continue
            titles = []
            for eid in record.get('eventIds', []):
                event = data['_events'][eid]
                titles.append(anchor(route(data['orchestraSlug'], eid), event['title']))
            copy = f'<p>{esc(record["note"])}</p>' if record.get('note') else ''
            records.append(f'''<li><span class="archive-year">{record['year']}</span><div><h4>{esc(record['title'])}</h4>{copy}<div class="archive-history-events">{''.join(titles)}</div>{source_links(data, record['sourceIds'])}</div></li>''')
        groups.append(f'<section class="archive-history-period" aria-labelledby="history-{start}"><p class="eyebrow">{start}—{end}</p><h3 id="history-{start}">{label}</h3><ol>{"".join(records)}</ol></section>')
    return f'''<section class="shell orchestra-section archive-history" id="history" aria-labelledby="archive-history-title"><div class="orchestra-section-heading"><div><p class="eyebrow">一些留下来的时刻</p><h2 id="archive-history-title">从 2002 年开始</h2></div><p>把历年专场的名字留下，也把每一场演出连回当年的记录。点击音乐会名称，查看已整理的曲目、照片与报道。</p></div>{stats_html(data)}<div class="archive-history-grid">{''.join(groups)}</div><p class="archive-small">只记录已有材料能够支持的年份与活动；早年只查到名称的专场，保留当时的名称和来源。名称异写与日期差异在对应活动页说明。</p></section>'''


def filter_form(data, *, kind='events'):
    years = sorted({y for x in data['events'] for y in x.get('years', [x['year']])}, reverse=True)
    categories = sorted({x['category'] for x in data['events']})
    return f'''<form class="archive-filter" hidden data-archive-form role="search" aria-label="筛选活动档案"><label>寻找活动或曲目<input name="aq" type="search" maxlength="180" data-archive-query placeholder="例如：青风抚乐、龙腾虎跃、中华音韵"></label><label>年份<select data-archive-year name="ay"><option value="">全部年份</option>{''.join(f'<option value="{y}">{y} 年</option>' for y in years)}</select></label><label>活动类型<select data-archive-category name="ac"><option value="">全部类型</option>{''.join(f'<option>{esc(c)}</option>' for c in categories)}</select></label><button class="button" type="reset">清除筛选</button></form>'''


def activities_html(data):
    cards = []
    for event in sorted(data['events'], key=lambda x: (x['year'], x.get('sortDate') or x.get('date') or str(x['year']), x['id']), reverse=True):
        url = route(data['orchestraSlug'], event['id'])
        photo = event_photo(data, event)
        image = f'<a class="archive-card-image" href="{url}" tabindex="-1" aria-hidden="true">{image_html(photo)}</a>' if photo else '<div class="archive-card-textmark" aria-hidden="true">音乐与相聚</div>'
        programme = event.get('programme') or {}
        songs = ' '.join(x['title'] for x in programme.get('items', []))
        search = ' '.join([event['title'], event['dateLabel'], ' '.join(str(y) for y in event.get('years', [event['year']])), event['category'], event.get('venue') or '', event['summary'], songs, *event.get('aliases', [])])
        counts = []
        if event.get('photoIds'):
            counts.append(str(len(event['photoIds'])) + ' 幅影像')
        if programme:
            counts.append(str(len(programme['items'])) + ' 首已记录曲目')
        years = ' '.join(str(y) for y in event.get('years', [event['year']]))
        cards.append(f'''<article class="archive-event-card" data-archive-entry data-search="{esc(search)}" data-year="{event['year']}" data-years="{years}" data-category="{esc(event['category'])}">{image}<div class="archive-card-copy"><p class="archive-card-meta">{esc(event['dateLabel'])}<span>{esc(event['category'])}</span></p><h3>{anchor(url, event['title'])}</h3><p>{esc(event['summary'])}</p><p class="archive-card-count">{' · '.join(counts) or '活动与来源记录'}</p>{anchor(url, '查看活动档案', 'archive-card-link')}</div></article>''')
    return f'''<section class="archive-activity-section" id="activities" aria-labelledby="archive-activities-title"><div class="shell" data-archive-filter><div class="orchestra-section-heading"><div><p class="eyebrow">专场 · 独奏 · 教学 · 校园 · 社区</p><h2 id="archive-activities-title">每一次相聚，都有来处。</h2></div><p>按年份、活动类型或曲名查找。每份档案把文字、照片、节目与原始出处放在一起。</p></div>{filter_form(data)}<p class="archive-filter-status" data-archive-status role="status" aria-live="polite">已整理 {len(data['events'])} 项活动</p><div class="archive-event-grid">{''.join(cards)}</div><div class="orchestra-empty" data-archive-empty hidden><h3>没有找到匹配的活动</h3><p>可以试试音乐会简称，或清除年份与活动类型条件。</p><button type="button" class="button" data-archive-reset>清除筛选</button></div><noscript><p>所有活动已列在下方；启用 JavaScript 后可按年份、类型和曲目筛选。</p></noscript></div></section>'''


def programmes_html(data):
    rows = []
    for event in sorted(data['events'], key=lambda x: (x['year'], x.get('date') or '', x['id']), reverse=True):
        programme = event.get('programme')
        if not programme:
            continue
        titles = '、'.join('《' + x['title'] + '》' for x in programme['items'][:5])
        extra = f'等 {len(programme["items"])} 首已记录曲目' if len(programme['items']) > 5 else ''
        rows.append(f'''<article class="archive-program-card"><p class="archive-card-meta">{esc(event['dateLabel'])}<span>{esc(programme['label'])}</span></p><h3>{anchor(route(data['orchestraSlug'], event['id']) + '#programme', event['title'])}</h3><p>{esc(titles + extra)}</p>{anchor(route(data['orchestraSlug'], event['id']) + '#programme', '打开曲目与回看入口', 'archive-card-link')}</article>''')
    return f'''<section class="shell orchestra-section" id="programmes" aria-labelledby="archive-programmes-title"><div class="orchestra-section-heading"><div><p class="eyebrow">沿着一首曲子，走进一场音乐会</p><h2 id="archive-programmes-title">节目单与曲目记录</h2></div><p>有完整海报的，按海报整理；只有报道的，注明已确认曲目。已核对的单曲链接可直接打开，其他曲目保留音乐会整体回看入口。</p></div><div class="archive-program-grid">{''.join(rows)}</div></section>'''


def albums_html(data):
    cards = []
    for event in sorted(data['events'], key=lambda x: (x['year'], x.get('date') or '', x['id']), reverse=True):
        photo = event_photo(data, event)
        if not photo:
            continue
        url = route(data['orchestraSlug'], event['id']) + '#photos'
        cards.append(f'''<a class="archive-album" href="{url}"><div>{image_html(photo)}<span>{len(event['photoIds'])} 幅</span></div><h3>{esc(event['title'])}</h3><p>{esc(event['dateLabel'])} · {esc(event['category'])}</p></a>''')
    return f'''<section class="shell orchestra-section" id="albums" aria-labelledby="archive-albums-title"><div class="orchestra-section-heading"><div><p class="eyebrow">让每张照片回到它的那一天</p><h2 id="archive-albums-title">按活动翻开相册</h2></div><p>这里整理了 {len(data['photos'])} 幅照片、海报与节目单。点击一组影像，查看完整图集及逐张出处；照片不自动播放。</p></div><div class="archive-album-grid">{''.join(cards)}</div></section>'''


def sources_html(data):
    rows = []
    for source in data['sources']:
        note = f'<p>{esc(source["note"])}</p>' if source.get('note') else ''
        rows.append(f'<li id="source-{esc(source["id"])}">{anchor(source["url"], source["title"])}<span>{esc(source["kind"])}</span>{note}</li>')
    return f'''<section class="shell orchestra-section archive-evidence" id="archive-sources" aria-labelledby="archive-sources-title"><div class="orchestra-section-heading"><div><p class="eyebrow">日期 · 图注 · 曲目 · 原始记录</p><h2 id="archive-sources-title">这份档案的依据</h2></div><p>整理日期：{esc(data['updatedAt'])}。活动日期与文章发布日期分别记录；资料之间有差异时，在活动页说明。</p></div><div class="archive-source-disclosure"><button hidden type="button" data-archive-source-toggle data-count="{len(data['sources'])}" aria-expanded="true" aria-controls="archive-source-list">收起 {len(data['sources'])} 项来源</button><ul id="archive-source-list" data-archive-source-list>{''.join(rows)}</ul></div></section>'''


def programme_html(data, event):
    programme = event.get('programme')
    if not programme:
        return ''
    songs = []
    for song in programme['items']:
        title = '《' + song['title'] + '》'
        main = anchor(song['url'], title) if song.get('url') else f'<strong>{esc(title)}</strong>'
        notes = [song[k] for k in ('form', 'note') if song.get(k)]
        action = anchor(song['url'], song.get('linkLabel', '观看单曲'), 'archive-song-link') if song.get('url') else ''
        evidence = source_links(data, song['sourceIds']) if song.get('sourceIds') else ''
        songs.append(f'<li><div>{main}<p>{esc(" · ".join(notes))}</p>{evidence}</div>{action}</li>')
    tag = 'ol' if programme.get('ordered') else 'ul'
    note = programme.get('note') or {'complete': '依据节目单整理；返场曲目单独注明。', 'selection': '现有材料仅能确认以下部分曲目。', 'mentioned': '以下曲目来自报道或年度总结，按资料列举顺序整理，不代表完整演出顺序。'}[programme['status']]
    videos = ''.join(anchor(x['url'], x['label'], 'button') for x in event.get('links', []) if x.get('kind') == 'video')
    return f'''<section class="archive-event-section" id="programme" aria-labelledby="programme-title"><p class="eyebrow">{esc(programme['label'])}</p><h2 id="programme-title">这一场，奏响了什么</h2><p>{esc(note)}</p><{tag} class="archive-song-list">{''.join(songs)}</{tag}><div class="actions">{videos}</div>{source_links(data, programme['sourceIds'])}</section>'''


def photos_html(data, event):
    photos = [data['_photos'][x] for x in event.get('photoIds', [])]
    if not photos:
        return ''
    figures = []
    for p in photos:
        credit = f'<p>{esc(p["credit"])}</p>' if p.get('credit') else ''
        figures.append(f'''<figure id="photo-{esc(p['id'])}" class="archive-photo archive-photo-{p['kind']}"><a href="{esc(p['src'])}" target="_blank" rel="noopener noreferrer" aria-label="查看大图：{esc(p['caption'])}">{image_html(p)}</a><figcaption><p class="archive-photo-date">{esc(p['dateLabel'])}</p><h3>{esc(p['caption'])}</h3><p>{esc(p['sourceLocation'])}</p>{credit}{source_links(data, p['sourceIds'])}</figcaption></figure>''')
    return f'''<section class="archive-event-section" id="photos" aria-labelledby="photos-title"><p class="eyebrow">{len(photos)} 幅影像 · 点击查看大图</p><h2 id="photos-title">这一刻的现场</h2><div class="archive-photo-grid">{''.join(figures)}</div></section>'''


def event_body(data, item, event):
    home = route(item['slug'])
    categories = event['category']
    venue = f'<span>{esc(event["venue"])}</span>' if event.get('venue') else ''
    links = ''.join(anchor(x['url'], x['label'], 'button') for x in event.get('links', []))
    paras = ''.join(f'<p>{esc(p)}</p>' for p in dict.fromkeys(event.get('paragraphs', [])) if p.strip() != event['summary'].strip())
    notes = ''.join(f'<li>{esc(n)}</li>' for n in event.get('notes', []))
    source_ids = list(dict.fromkeys(event['sourceIds'] + (event.get('programme') or {}).get('sourceIds', []) + [sid for song in (event.get('programme') or {}).get('items', []) for sid in song.get('sourceIds', [])] + [sid for pid in event.get('photoIds', []) for sid in data['_photos'][pid]['sourceIds']]))
    source_items = []
    for sid in source_ids:
        s = data['_sources'][sid]
        source_items.append(f'<li>{anchor(s["url"], s["title"])}<p>{esc(s.get("note", ""))}</p></li>')
    adjacent = [x for x in data['events'] if x['id'] != event['id'] and x['year'] == event['year']][:4]
    more = ''.join(anchor(route(item['slug'], x['id']), x['title']) for x in adjacent)
    photo = event_photo(data, event)
    hero = f'<figure class="archive-event-hero-photo">{image_html(photo, True)}<figcaption>{esc(photo["caption"])}</figcaption></figure>' if photo else ''
    return f'''<div class="orchestra-showcase archive-event-page"><section class="archive-event-hero"><div class="shell"><nav class="orchestra-breadcrumbs" aria-label="面包屑"><ol><li><a href="/scores/">国乐谱汇</a></li><li><a href="/scores/orchestras/">高校乐团风采</a></li><li><a href="{home}">NMOU</a></li><li><span aria-current="page">{esc(event['title'])}</span></li></ol></nav><p class="eyebrow">NMOU · {esc(categories)}</p><h1>{esc(event['title'])}</h1><div class="archive-event-meta"><span>{esc(event['dateLabel'])}</span>{venue}</div><p class="archive-event-lede">{esc(event['summary'])}</p><div class="actions">{links}<a class="button" href="{home}#activities">返回活动档案</a></div>{hero}</div></section><div class="shell archive-event-layout"><article><section class="archive-event-section" id="record"><h2>活动记录</h2>{paras}{source_links(data,event['sourceIds'])}</section>{programme_html(data,event)}{photos_html(data,event)}<section class="archive-event-section archive-record-evidence" id="evidence"><h2>资料与图注依据</h2><ul>{''.join(source_items)}</ul>{'<h3>名称与日期说明</h3><ul>' + notes + '</ul>' if notes else ''}<p class="archive-small">整理日期：{esc(data['updatedAt'])}。如有可补充的原始节目单、照片或勘误，欢迎<a href="/scores/orchestras/submit/">提交资料</a>。</p></section></article><aside class="archive-event-aside"><h2>在这份档案里</h2><nav aria-label="活动页章节"><a href="#record">活动记录</a>{'<a href="#programme">曲目与回看</a>' if event.get('programme') else ''}{'<a href="#photos">现场影像</a>' if event.get('photoIds') else ''}<a href="#evidence">资料与图注依据</a></nav>{'<h3>同年的其他记录</h3><div class="archive-related">' + more + '</div>' if more else ''}<a class="archive-back" href="{home}#history">回到乐团时间线</a></aside></div></div>'''


def build_event_pages(api, item, data, emit):
    routes = []
    for event in data['events']:
        target = route(item['slug'], event['id'])
        photo = event_photo(data, event)
        schema = {'@context': 'https://schema.org', '@type': 'WebPage', 'url': api.BASE + target, 'name': event['title'] + '｜NMOU 活动档案', 'description': event['summary'], 'inLanguage': 'zh-CN', 'dateModified': data['updatedAt'], 'isPartOf': {'@type': 'CollectionPage', 'url': api.BASE + route(item['slug'])}, 'citation': [{'@type': 'CreativeWork', 'name': data['_sources'][x]['title'], 'url': api.BASE + data['_sources'][x]['url'] if data['_sources'][x]['url'].startswith('/') else data['_sources'][x]['url']} for x in event['sourceIds']]}
        emit(api, target, event['title'] + ' · NMOU 活动档案', event['summary'], event_body(data, item, event), schema, photo)
        routes.append(target)
    return routes
