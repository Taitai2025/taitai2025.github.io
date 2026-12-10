"""Render score publication and access evidence independently from site downloads."""
import json
from collections import defaultdict
from html import escape
from pathlib import Path
from urllib.parse import urlparse


ROUTE = '/scores/sources/publication/'
DATA = Path(__file__).resolve().parent.parent / 'scores/data/publication-evidence.json'
SCO = '新加坡华乐团'
LABELS = {
    'published': '已出版',
    'publicScore': '可公开检索 · 总谱',
    'publicParts': '可公开检索 · 部分分谱',
    'publicReduction': '可公开检索 · 缩编谱',
    'listedScore': '官网列有总谱',
    'rental': '出版机构提供租谱',
    'programme': '演出资料可查',
}


def https(url):
    address = urlparse(url)
    if address.scheme != 'https' or not address.netloc or address.username or address.password:
        raise ValueError('Expected a public HTTPS source URL')


def labels(row):
    kinds = (row['kind'],*row.get('additionalKinds',[]))
    if len(set(kinds))!=len(kinds) or any(kind not in LABELS for kind in kinds):
        raise ValueError(f'Invalid publication labels for {row["title"]}')
    return tuple(LABELS[kind] for kind in kinds)


def read(works):
    data = json.loads(DATA.read_text(encoding='utf-8'))
    slugs = {work['slug'] for work in works}
    by_work = defaultdict(list)
    for evidence in data['evidence']:
        https(evidence['url'])
        if evidence.get('sourceUrl'):
            https(evidence['sourceUrl'])
        labels(evidence)
        if not evidence['edition'] or not evidence['terms'] or evidence.get('collection') not in (None,SCO):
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


def publication_status(rows):
    kinds = {kind for row in rows for kind in (row['kind'], *row.get('additionalKinds', []))}
    if 'published' in kinds:
        return '已查到原谱的出版记录。具体版次和对应乐章见下方。'
    if 'rental' in kinds:
        return '可以向出版机构租谱。正式出版版次还在核对。'
    if kinds & {'publicScore', 'publicParts', 'publicReduction', 'listedScore'}:
        return '可以在原机构查到谱本。正式出版信息还在核对。'
    if 'programme' in kinds:
        return '已查到演出资料。原谱的出版信息还在核对。'
    return '原谱的出版版次还在核对。'


def work_access_status(rows):
    activity_limited = any(
        urlparse(row['url']).hostname in {'hkco.org', 'www.hkco.org'}
        and '活动' in row['terms'] and ('限定' in row['terms'] or '只供' in row['terms'])
        for row in rows
    )
    if activity_limited:
        return '香港中乐团的活动限定谱可以在原站查阅。用于其他活动或转载之前，请看对应谱本的说明。本站简谱的转载范围还在核对。'
    return '可以按本页的方式查谱。转载电子谱、发行改编版或用于商业用途前，请向对应谱本的权利人确认。'


def rights_facts(api, publication, access):
    return api.fact_list([('出版情况', publication), ('怎样查阅与使用', access)])


def work_evidence(api, works):
    summary = rights_facts(api, publication_status(works), work_access_status(works))
    note = '<p class="meta">下方的出版记录对应列出的原谱。对照版式和乐章时，请打开相应版次；转载请查该版许可。</p>'
    if not works:
        return f'<section class="shell"><h2>原谱出处与许可</h2>{summary}<p>{api.anchor(ROUTE, "查看已查到的谱源")}</p></section>'
    cards = ''.join(
        f'<article class="card"><h3>{escape(" / ".join(labels(row)))}</h3><p>{escape(row["edition"])}</p>'
        f'{source_links(api,row)}<p class="meta">{escape(row["terms"])}</p></article>'
        for row in works
    )
    return f'<section class="shell"><h2>原谱出处与许可</h2>{summary}{note}<div class="cards two">{cards}</div><p>{api.anchor(ROUTE, "浏览出版与公开谱源")}</p></section>'


CC_ACCESS = {
    'https://creativecommons.org/licenses/by/3.0/': ('CC BY 3.0', '可按 CC BY 3.0 转载与改编，包括商业用途；须署名、提供许可链接并说明改动。'),
    'https://creativecommons.org/licenses/by-sa/3.0/': ('CC BY-SA 3.0', '可按 CC BY-SA 3.0 转载与改编，包括商业用途；须署名、提供许可链接、说明改动，改编版按相同许可分享。'),
    'https://creativecommons.org/licenses/by-nc/4.0/': ('CC BY-NC 4.0', '可按 CC BY-NC 4.0 非商业转载与改编；须署名、提供许可链接并说明改动。商业使用与售卖需另获授权。'),
}


def free_access_status(record):
    declared = record.get('license_name', record.get('license', ''))
    license_url = record.get('licenseUrl', record.get('license', ''))
    if license_url in CC_ACCESS:
        name, scope = CC_ACCESS[license_url]
        if not declared.startswith('CC ') or declared == name:
            return scope
        return '这个版本的许可名称和链接需要再确认。使用前请查看原站说明。'
    if declared.startswith('公版（'):
        return '原站将这一版标为公版，可以到原站查阅或下载。转载前请核对公版适用地区和该扫描或排印版本的说明。现代改编版请查看对应的许可。'
    return '本页列有原始出处。转载、改编或售卖前，请到原站确认这个版本的使用许可。'


def free_work_evidence(api, record, *, composer_source=False):
    publication = ('作曲者公开了原谱。正式出版信息还在核对。' if composer_source
                   else '页面已列出原谱版次。正式出版记录还在核对。')
    facts = rights_facts(api, publication, free_access_status(record))
    return f'<section class="shell"><h2>出版与使用范围</h2>{facts}<p class="meta">本页说明适用于列出的谱本。完整许可和署名要求可以到原站查看。</p></section>'


def source_links(api,row):
    links=[api.anchor(row['url'],row['source'])]
    if row.get('sourceUrl'):
        label='原机构目录及获取条件' if row.get('collection')==SCO else '相关出处与说明'
        links.append(api.anchor(row['sourceUrl'],label))
    return '<p>'+' · '.join(links)+'</p>'


def search_cards(api,data,scope):
    return [api.card(row['title'],row['edition'],row['url'],badges=labels(row),meta=row['terms'],
                     attrs=api.filter_attr(' '.join([row['title'],row['edition'],row['source']]),scope,title=row['title']),
                     extra=source_links(api,row)) for row in data['evidence']]


def build(api, data):
    evidence = defaultdict(list)
    scopes = ['香港中乐团']
    for row in data['evidence']:
        group = row.get('collection','')
        badges = labels(row)
        card_scopes = [*badges,*([group] if group else [])]
        scopes.extend(card_scopes)
        links = source_links(api,row)
        if 'slug' in row:
            links += '<p>' + api.anchor('/scores/work/' + row['slug'] + '/', '本站相关版本') + '</p>'
        attrs = api.filter_attr(' '.join([row['title'], row['edition'], row['source'], group]), '|'.join(card_scopes), title=row['title'])
        evidence[group].append(api.card(row['title'],row['edition'],row['url'],badges=badges,meta=row['terms'],attrs=attrs,extra=links))
    grouped = defaultdict(list)
    for row in data['hkco']:
        editions = ' · '.join(str(value) for value in (row['edition'], row['composer'], row['arranger']) if value)
        sources = ' · '.join(api.anchor(score['url'],f'总谱 PDF（{score["pages"]} 页）') for score in row['scores'])
        link = api.anchor(row['detail'], f'原站详情（{row["parts"]} 个分谱入口）')
        attrs = api.filter_attr(' '.join([row['title'], editions, '香港中乐团']), '香港中乐团', title=row['title'])
        grouped[row['group']].append(f'<article class="card"{attrs}><h3>{escape(row["title"])}</h3><p>{escape(editions)}</p><p>{sources} · {link}</p><p class="meta">{escape(row["terms"])}</p></article>')
    body = api.hero('曲谱资料库', '出版与公开谱源', '核对具体乐谱版本的出版、原机构查阅入口与使用条件。',
                    '<div class="hero-actions">' + api.anchor(ROUTE+'#hkco','香港中乐团原谱目录','button') +
                    api.anchor(ROUTE+'#sco','新加坡华乐团教育总谱','button') + api.anchor('/scores/arrangements/licensed/','非商业授权简谱','button') + api.anchor('/scores/sources/','回到总谱导航','button') + '</div>')
    body += '<section class="shell"><p class="callout">找原谱时，先对一下作品、编配和版次。准备演出、分享整套谱、公开改编或售卖时，请打开所用版本的授权说明。</p><h2>已对照的作品</h2>'
    body += api.fields_search(scopes,scope_label='谱源类型')
    body += api.grid(evidence['']) + '</section>'
    body += f'<section class="shell" id="sco"><h2>新加坡华乐团教育总谱</h2><p>{len(evidence[SCO])} 部已出版的简化版。符合条件的学校、社区中心和非专业乐团可依原站说明免费演出。演奏分谱请向新加坡华乐团申请。</p>{api.grid(evidence[SCO])}</section>'
    body += f'<section class="shell" id="hkco"><h2>香港中乐团公开谱源</h2><p>{len(data["hkco"])} 个原站曲谱版本。直接按版本查看总谱与分谱入口，使用条件按对应谱本说明。</p>'
    for group, cards in grouped.items():
        body += f'<h3>{escape(group)}</h3>' + api.grid(cards)
    body += f'</section><section class="shell"><p class="meta">最近核对 <time datetime="{escape(data["checkedAt"])}">{escape(data["checkedAt"])}</time>。</p></section>'
    body += '<p hidden data-filter-empty class="shell callout">试试只输入主标题，或清除当前筛选。</p>'
    api.output(ROUTE, '曲谱出版记录、原机构出处与许可', '查阅原谱出版与馆藏依据、香港中乐团与新加坡华乐团原谱及许可说明。', body,
               active='/scores/sources/', script='/scores/filters.js')
