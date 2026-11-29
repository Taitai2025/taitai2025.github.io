"""Render score publication and access evidence independently from site downloads."""
import json
from collections import defaultdict
from html import escape
from pathlib import Path
from urllib.parse import urlparse


ROUTE = '/scores/sources/publication/'
DATA = Path(__file__).resolve().parent.parent / 'scores/data/publication-evidence.json'
LABELS = {
    'published': '已出版',
    'publicScore': '可公开检索 · 总谱',
    'publicParts': '可公开检索 · 部分分谱',
    'listedScore': '官网列有总谱',
    'rental': '出版机构提供租谱',
    'programme': '演出资料可查',
}


def https(url):
    address = urlparse(url)
    if address.scheme != 'https' or not address.netloc or address.username or address.password:
        raise ValueError('Expected a public HTTPS source URL')


def read(works):
    data = json.loads(DATA.read_text(encoding='utf-8'))
    slugs = {work['slug'] for work in works}
    by_work = defaultdict(list)
    for evidence in data['evidence']:
        https(evidence['url'])
        if evidence['kind'] not in LABELS or not evidence['edition'] or not evidence['terms']:
            raise ValueError(f'Incomplete score evidence for {evidence["title"]}')
        if slug := evidence.get('slug'):
            if slug not in slugs:
                raise ValueError(f'No corresponding library work for {slug}')
            by_work[slug].append(evidence)
    hkco_pages = set()
    for row in data['hkco']:
        https(row['detail'])
        if row['detail'] in hkco_pages or not row['terms'] or not row['scores']:
            raise ValueError(f'Incomplete HKCO edition for {row["title"]}')
        hkco_pages.add(row['detail'])
        for score in row['scores']:
            https(score['url'])
            if not isinstance(score['pages'], int) or score['pages'] < 1:
                raise ValueError(f'No verified page count for {row["title"]}')
    return data, by_work


def work_evidence(api, works):
    if not works:
        return f'<section class="shell"><h2>原谱出处与许可</h2><p>出版记录与公开获取方式待核。已收录的简谱版本仍按本条目列明的方式查阅。</p><p>{api.anchor(ROUTE, "浏览已核对的谱源")}</p></section>'
    cards = ''.join(
        f'<article class="card"><h3>{escape(LABELS[row["kind"]])}</h3><p>{escape(row["edition"])}</p>'
        f'<p>{api.anchor(row["url"],row["source"])}</p><p class="meta">{escape(row["terms"])}</p></article>'
        for row in works
    )
    return f'<section class="shell"><h2>原谱出处与许可</h2><div class="cards two">{cards}</div><p>{api.anchor(ROUTE, "查阅版本证据索引")}</p></section>'


def build(api, data):
    evidence = []
    for row in data['evidence']:
        label = LABELS[row['kind']]
        links = '<p>' + api.anchor(row['url'], row['source']) + '</p>'
        if 'slug' in row:
            links += '<p>' + api.anchor('/scores/work/' + row['slug'] + '/', '本站相关版本') + '</p>'
        attrs = api.filter_attr(' '.join([row['title'], row['edition'], row['source']]), label, title=row['title'])
        evidence.append(api.card(row['title'],row['edition'],row['url'],badges=(label,),meta=row['terms'],attrs=attrs,extra=links))
    grouped = defaultdict(list)
    for row in data['hkco']:
        editions = ' · '.join(str(value) for value in (row['edition'], row['composer'], row['arranger']) if value)
        sources = ' · '.join(api.anchor(score['url'],f'总谱 PDF（{score["pages"]} 页）') for score in row['scores'])
        link = api.anchor(row['detail'], f'原站详情（{row["parts"]} 个分谱入口）')
        attrs = api.filter_attr(' '.join([row['title'], editions, '香港中乐团']), '香港中乐团', title=row['title'])
        grouped[row['group']].append(f'<article class="card"{attrs}><h3>{escape(row["title"])}</h3><p>{escape(editions)}</p><p>{sources} · {link}</p><p class="meta">{escape(row["terms"])}</p></article>')
    body = api.hero('曲谱资料库', '出版与公开谱源', '核对具体乐谱版本的出版、原机构查阅入口与使用条件。',
                    '<div class="hero-actions">' + api.anchor(ROUTE+'#hkco','香港中乐团原谱目录','button') + api.anchor('/scores/sources/','回到总谱导航','button') + '</div>')
    body += '<section class="shell"><p class="callout">出版记录、免费查阅与使用权限分开记录。转发整套谱、制作改编、演出使用和售卖，请核对对应版本的授权。相近标题或同作者的不同编配，分别看版次。</p><h2>已对照的作品</h2>'
    body += api.fields_search([LABELS[row['kind']] for row in data['evidence']] + ['香港中乐团'],scope_label='证据')
    body += api.grid(evidence) + '</section>'
    body += f'<section class="shell" id="hkco"><h2>香港中乐团公开谱源</h2><p>{len(data["hkco"])} 个原站曲谱版本。直接按版本查看总谱与分谱入口，使用条件按对应谱本说明。</p>'
    for group, cards in grouped.items():
        body += f'<h3>{escape(group)}</h3>' + api.grid(cards)
    body += f'</section><section class="shell"><p class="meta">最近核对 <time datetime="{escape(data["checkedAt"])}">{escape(data["checkedAt"])}</time>。</p></section>'
    body += '<p hidden data-filter-empty class="shell callout">没有匹配记录。试试缩短曲名或清除条件。</p>'
    api.output(ROUTE, '曲谱出版记录、原机构出处与许可', '查阅原谱出版与馆藏依据、香港中乐团分级原谱及许可说明。', body,
               active='/scores/sources/', script='/scores/filters.js')
