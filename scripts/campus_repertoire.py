"""Publish programmes from orchestra archives and individually sourced additions."""
from hashlib import sha256
from html import escape
import json
import re
import unicodedata
from urllib.parse import urlencode

import orchestra_archive


ROUTE = '/scores/repertoire-index/'
LABELS = {'complete': '完整节目单', 'selection': '部分节目', 'mentioned': '材料提及'}
MIN_PROGRAMME_WORKS = 3


def read_json(path):
    return json.loads(path.read_text(encoding='utf-8'))


def event_key(slug, date, title):
    if not date:
        return None
    return slug, date, normalized_title(title)


def normalized_title(title):
    return ''.join(char for char in unicodedata.normalize('NFKC', title).casefold() if char.isalnum())


def add_contributions(orchestras, programmes, contributions):
    existing = {}
    for row in programmes:
        key = event_key(row['orchestra'], row['date'], row['event'])
        if key:
            existing.setdefault(key, []).append(row)
    for slug, record in contributions.items():
        profile = record['profile']
        if profile['state'] != 'ready':
            continue
        for event in record['events']:
            if event['status'] != 'completed' or not event['programme'] or not event.get('programmeIsSinglePerformance', True):
                continue
            title, date = event['title'], event['date'] or ''
            detail = f'/scores/orchestras/{slug}/#{event["id"]}'
            found = existing.get(event_key(slug, date, title), [])
            official = [{'url': detail, 'label': '本团节目档案'}, *event['sourceLinks']]
            if len(found) == 1:
                saved = found[0]
                saved.setdefault('additionalSources', []).extend(official)
                # An update adds track information without losing the archive's
                # order, attribution, performances and source-backed tracks.
                previous = {event_key(slug, date, song['title']) for song in saved['items']}
                saved['items'].extend(song for song in event['programme']
                                      if event_key(slug, date, song['title']) not in previous)
                continue
            orchestras.setdefault(slug, {'name': profile['name'], 'shortName': profile['name'],
                                         'aliases': profile.get('aliases',[])})
            year = re.match(r'^(\d{4})(?:-|\s*年|$)', date or event['dateLabel'])
            basis = '公开资料整理' if profile.get('publicationBasis') == 'public-source' else '乐团自主供稿'
            programmes.append({'orchestra': slug, 'event': title, 'date': date,
                'dateLabel': event['dateLabel'], 'year': int(year[1]) if year else None,
                'status': event['programmeStatus'], 'label': basis,
                'ordered': event['programmeStatus']=='complete', 'source': detail, 'sourceLabel': '本团演出与节目及出处',
                'additionalSources': event['sourceLinks'], 'items': event['programme']})


def collect(root, contributions=None):
    directory = root / 'scores/orchestras'
    orchestras = {entry['slug']: entry for entry in read_json(directory / 'data.json')['orchestras']}
    programmes = []
    for slug in orchestras:
        archive_path = directory / slug / 'archive.json'
        if not archive_path.is_file():
            continue
        for event in read_json(archive_path)['events']:
            programme = event.get('programme')
            if programme:
                programmes.append({
                    'orchestra': slug, 'event': event['title'], 'date': event.get('date') or '',
                    'dateLabel': event['dateLabel'], 'year': event.get('year'),
                    'label': programme['label'], 'status': programme['status'],
                    'ordered': programme.get('ordered', False), 'note': programme.get('note'),
                    'source': orchestra_archive.route(slug, event['id']) + '#programme',
                    'sourceLabel': '活动资料与节目出处', 'items': programme['items'],
                })
    additions = read_json(root / ROUTE.strip('/') / 'programmes.json')
    for entry in additions:
        if entry['orchestra'] not in orchestras or not entry['items'] or not entry['source'].startswith('https://'):
            raise ValueError(f'Programme requires a known orchestra, a source and recorded works: {entry["event"]}')
        programme = {**entry, 'status': 'selection'}
        if anchor := entry.get('detailAnchor'):
            slug = entry['orchestra']
            identity = normalized_title(entry['event'])
            matches = [row for row in orchestras[slug]['timeline']
                       if row.get('id') == anchor and normalized_title(row['title']) == identity]
            if len(matches) != 1 or not re.fullmatch(r'event-[a-z0-9]+(?:-[a-z0-9]+)*', anchor):
                raise ValueError(f'Programme needs one matching showcase record: {entry["event"]}')
            programme['additionalSources'] = [{'url': f'/scores/orchestras/{slug}/#{anchor}',
                                                'label': '本团同场记录'}]
        programmes.append(programme)
    if contributions:
        add_contributions(orchestras, programmes, contributions)
    programmes = [row for row in programmes
                  if len({normalized_title(item['title']) for item in row['items']} - {''}) >= MIN_PROGRAMME_WORKS]
    programmes.sort(key=lambda row: (row['year'] or 0, row['date'], row['event']), reverse=True)
    return orchestras, programmes


def asset(root, filename):
    path = root / ROUTE.strip('/') / filename
    return ROUTE + filename + '?v=' + sha256(path.read_bytes()).hexdigest()[:12]


def work_programmes(api, works, orchestras, programmes):
    by_title = {}
    for programme in programmes:
        titles = {normalized_title(item['title']) for item in programme['items']}
        for title in titles - {''}:
            by_title.setdefault(title, []).append(programme)

    sections = {}
    for work in works:
        title = work['title']
        matches = by_title.get(normalized_title(title), [])
        if not matches:
            continue

        rows = []
        for programme in matches[:3]:
            group = orchestras[programme['orchestra']]['shortName']
            link = api.anchor(programme['source'], programme['event'])
            rows.append(f'<li>{link} <small>{escape(group)} · {escape(programme["dateLabel"])}</small></li>')

        query = urlencode({'q': title, 'match': 'title'})
        link = api.anchor(f'{ROUTE}?{query}#repertoire-title', f'查看全部 {len(matches)} 份节目记录')
        sections[work['slug']] = f'''<section class="shell" id="campus-programmes" aria-labelledby="campus-programme-title">
  <article class="card"><h2 id="campus-programme-title">高校节目单里的同名曲目</h2>
  <p>这些节目单列过《{escape(title)}》。各场使用的版本与编配可从节目出处查起。</p>
  <ul>{''.join(rows)}</ul><p class="actions">{link}</p></article>
</section>'''
    return sections


def programme_card(api, orchestra, entry):
    title = entry['event']
    track_rows = []
    for song in entry['items']:
        tags = ' · '.join(song[key] for key in ('form', 'composer', 'note') if song.get(key))
        song_search = f'{song["title"]} {tags}'
        query = urlencode({'q': song['title']})
        score = api.anchor('/scores/search/?' + query, '找谱')
        video = api.anchor(song['url'], song.get('linkLabel') or '回看') if song.get('url') else ''
        description = f'<small>{escape(tags)}</small>' if tags else ''
        track_rows.append(f'<li data-repertoire-song="{escape(song_search, quote=True)}"'
                          f' data-repertoire-title="{escape(song["title"], quote=True)}">'
                          f'<div><strong>《{escape(song["title"])}》</strong>{description}</div>'
                          f'<span class="repertoire-track-links">{video}{score}</span></li>')
    scope = LABELS[entry['status']]
    note = f'<p>{escape(entry["note"])}</p>' if entry.get('note') else ''
    evidence = api.anchor(entry['source'], entry['sourceLabel'])
    evidence += ''.join(api.anchor(row['url'], row['label']) for row in entry.get('additionalSources', []))
    group = api.anchor('/scores/orchestras/' + entry['orchestra'] + '/', orchestra['shortName'])
    list_tag = 'ol' if entry.get('ordered') else 'ul'
    search = ' '.join((title, orchestra['name'], orchestra['shortName'], entry['dateLabel'], entry['label'],
                       *orchestra.get('aliases', [])))
    return f'''<details class="repertoire-card" data-repertoire-card
 data-orchestra="{escape(entry['orchestra'], quote=True)}" data-year="{entry['year'] or ''}"
 data-search="{escape(search, quote=True)}">
  <summary><span><small>{escape(orchestra['shortName'])} · {escape(entry['dateLabel'])}</small>
  <strong>{escape(title)}</strong></span><span class="repertoire-card-count">{len(track_rows)} 条曲目</span></summary>
  <div class="repertoire-card-body"><p class="repertoire-scope">{escape(scope)} · {escape(entry['label'])}</p>{note}
  <{list_tag} class="repertoire-tracks">{''.join(track_rows)}</{list_tag}>
  <footer class="repertoire-card-footer">{evidence}{group}</footer></div>
</details>'''


def build(api, orchestras, programmes):
    slugs = {entry['orchestra'] for entry in programmes}
    years = sorted({entry['year'] for entry in programmes if entry['year']}, reverse=True)
    group_options = ''.join(f'<option value="{escape(slug, quote=True)}">{escape(group["name"])}</option>'
                            for slug, group in orchestras.items() if slug in slugs)
    year_options = ''.join(f'<option value="{year}">{year} 年</option>' for year in years)
    cards = ''.join(programme_card(api, orchestras[entry['orchestra']], entry) for entry in programmes)
    tracks = sum(len(entry['items']) for entry in programmes)
    body = f'''<div class="repertoire-page" data-campus-repertoire>
  <section class="repertoire-hero"><div class="frame">
    <nav aria-label="面包屑"><a href="/scores/">国乐同台</a><span aria-hidden="true">/</span>演出曲目</nav>
    <h1>演出曲目</h1><p>收录能核实本团演奏过至少 {MIN_PROGRAMME_WORKS} 首曲目的演出。可按乐团、年份或曲名筛选，每份记录附有节目出处。</p>
    <dl><div><dt>乐团</dt><dd>{len(slugs)}</dd></div><div><dt>节目记录</dt><dd>{len(programmes)}</dd></div>
    <div><dt>曲目出现次数</dt><dd>{tracks}</dd></div></dl>
  </div></section>
  <section class="shell repertoire-results" aria-labelledby="repertoire-title">
    <div class="repertoire-heading"><h2 id="repertoire-title">节目记录</h2><a href="/scores/orchestras/submit/">补充节目单</a></div>
    <form class="repertoire-filter" hidden data-repertoire-form role="search" aria-label="筛选演出曲目">
      <label>关键词<input type="search" name="q" maxlength="100" placeholder="曲名、乐器或音乐会"></label>
      <label>乐团<select name="orchestra"><option value="">全部乐团</option>{group_options}</select></label>
      <label>演出年份<select name="year"><option value="">全部年份</option>{year_options}</select></label>
      <button type="reset">清空筛选</button>
      <label class="repertoire-filter-exact"><input type="checkbox" name="exact">只匹配完整曲名</label>
    </form>
    <p class="repertoire-count" role="status" data-repertoire-count hidden></p>
    <p class="repertoire-empty" data-repertoire-empty hidden>没找到符合条件的节目。可以换个关键词、取消完整曲名匹配，或试试其他年份。</p>
    <div class="repertoire-list">{cards}</div>
  </section>
</div>'''
    api.output(ROUTE, '演出曲目', '查询高校乐团多曲目的演出、节目单和节目出处。',
               body, active=ROUTE, script=asset(api.REPO, 'repertoire.js'),
               styles=(asset(api.REPO, 'repertoire.css'),),
               social_image=('/assets/images/music/nmou-archive-p-ustc-2023-heyinian-01.webp',
                             '中国科学技术大学学生民族乐团在合肥大剧院演出', 1800, 1201))
