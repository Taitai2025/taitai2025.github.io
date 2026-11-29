"""Publish programmes from orchestra archives and individually sourced additions."""
from hashlib import sha256
from html import escape
import json
from pathlib import Path
from urllib.parse import urlencode

import orchestra_archive


ROUTE = '/scores/repertoire-index/'
LABELS = {'complete': '完整节目单', 'selection': '部分节目', 'mentioned': '材料提及'}


def read_json(path):
    return json.loads(path.read_text(encoding='utf-8'))


def collect(root):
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
        programmes.append({**entry, 'status': 'selection'})
    programmes.sort(key=lambda row: (row['year'] or 0, row['date'], row['event']), reverse=True)
    return orchestras, programmes


def asset(root, filename):
    path = root / ROUTE.strip('/') / filename
    return ROUTE + filename + '?v=' + sha256(path.read_bytes()).hexdigest()[:12]


def programme_card(api, orchestra, entry):
    title = entry['event']
    track_rows = []
    for song in entry['items']:
        tags = ' · '.join(song.get(key, '') for key in ('form', 'note') if song.get(key))
        song_search = f'{song["title"]} {tags}'
        query = urlencode({'q': song['title']})
        score = api.anchor('/scores/search/?' + query, '找谱')
        video = api.anchor(song['url'], song.get('linkLabel') or '回看') if song.get('url') else ''
        description = f'<small>{escape(tags)}</small>' if tags else ''
        track_rows.append(f'<li data-repertoire-song="{escape(song_search, quote=True)}">'
                          f'<div><strong>《{escape(song["title"])}》</strong>{description}</div>'
                          f'<span class="repertoire-track-links">{video}{score}</span></li>')
    scope = LABELS[entry['status']]
    note = f'<p>{escape(entry["note"])}</p>' if entry.get('note') else ''
    evidence = api.anchor(entry['source'], entry['sourceLabel'])
    group = api.anchor('/scores/orchestras/' + entry['orchestra'] + '/', orchestra['shortName'])
    list_tag = 'ol' if entry.get('ordered') else 'ul'
    search = ' '.join((title, orchestra['name'], orchestra['shortName'], entry['dateLabel'], entry['label']))
    return f'''<details class="repertoire-card" data-repertoire-card
 data-orchestra="{escape(entry['orchestra'], quote=True)}" data-year="{entry['year'] or ''}"
 data-search="{escape(search, quote=True)}">
  <summary><span><small>{escape(orchestra['shortName'])} · {escape(entry['dateLabel'])}</small>
  <strong>{escape(title)}</strong></span><span class="repertoire-card-count">{len(track_rows)} 条曲目</span></summary>
  <div class="repertoire-card-body"><p class="repertoire-scope">{escape(scope)} · {escape(entry['label'])}</p>{note}
  <{list_tag} class="repertoire-tracks">{''.join(track_rows)}</{list_tag}>
  <footer class="repertoire-card-footer">{evidence}{group}</footer></div>
</details>'''


def build(api):
    orchestras, programmes = collect(api.REPO)
    slugs = {entry['orchestra'] for entry in programmes}
    years = sorted({entry['year'] for entry in programmes if entry['year']}, reverse=True)
    group_options = ''.join(f'<option value="{escape(slug, quote=True)}">{escape(group["name"])}</option>'
                            for slug, group in orchestras.items() if slug in slugs)
    year_options = ''.join(f'<option value="{year}">{year} 年</option>' for year in years)
    cards = ''.join(programme_card(api, orchestras[entry['orchestra']], entry) for entry in programmes)
    tracks = sum(len(entry['items']) for entry in programmes)
    body = f'''<div class="repertoire-page" data-campus-repertoire>
  <section class="repertoire-hero"><div class="frame">
    <nav aria-label="面包屑"><a href="/scores/">国乐谱汇</a><span aria-hidden="true">/</span>演出曲目</nav>
    <h1>演出曲目</h1><p>沿着历年节目单看各校选曲，按乐团、年份或曲名查找。每份记录附有节目出处。</p>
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
    </form>
    <p class="repertoire-count" role="status" data-repertoire-count hidden></p>
    <p class="repertoire-empty" data-repertoire-empty hidden>没有符合当前筛选的节目。可缩短关键词或选择其他年份。</p>
    <div class="repertoire-list">{cards}</div>
  </section>
</div>'''
    api.output(ROUTE, '演出曲目', '查询高校乐团历年节目单、曲目、演出视频和已核实的稿源。',
               body, active=ROUTE, script=asset(api.REPO, 'repertoire.js'),
               styles=(asset(api.REPO, 'repertoire.css'),))
