"""Build the evidence-backed university orchestra showcase.

Integration: ``build_showcase(api)`` before the main generator writes its sitemap.
The shared ``api.output`` supplies navigation, styles and route registration; this
module owns only /scores/orchestras/ and never changes the shared shell.
"""

from html import escape
from hashlib import sha256
import json
from pathlib import Path
import re
from urllib.parse import quote, urlencode, urlparse
import orchestra_archive
import orchestra_contributions

ROOT = Path(__file__).resolve().parent.parent
DIRECTORY = '/scores/orchestras/'
DATA = ROOT / 'scores/orchestras/data.json'
STYLE = '/scores/orchestras/showcase.css'
SCRIPT = '/scores/orchestras/showcase.js'
CONTACT = '/scores/orchestras/submit/'
CONTACT_DETAILS = json.loads((ROOT / 'scores/community/config.json').read_text(encoding='utf-8'))
INTAKE_EMAIL = CONTACT_DETAILS['email']
INTAKE_WECHAT = CONTACT_DETAILS['wechat']
INTAKE_QQ = CONTACT_DETAILS['qq']
INTAKE_MAILTO = 'mailto:' + INTAKE_EMAIL + '?subject=' + quote('【国乐谱汇·高校乐团投稿】学校与乐团名称')

INTAKE_TEMPLATE = f'''高校乐团 · 收录资料草稿

此文件是资料准备模板；下载或填写不会自动提交。
请核对后，将资料与照片作为附件发至 {INTAKE_EMAIL}。
邮件主题建议：【国乐谱汇·高校乐团投稿】学校与乐团名称
也可联系站点维护者：微信 {INTAKE_WECHAT} / QQ {INTAKE_QQ}。
专属收录页面：https://taitai2025.github.io{CONTACT}

乐团正式名称：
英文名称、简称或昵称（可选）：
所属高校：
国家或地区 / 城市：
成立年月及可核对的出处：
乐团简介与特点：
声部与主要活动：
官方主页或公开账号：
音乐会名称、年份及官方公开视频链接：
图片名称、实际内容、拍摄时间、摄影者（如已知）：
图片出处与展示授权范围：
介绍文字出处与授权范围：
资料核对日期：
需要更新或尚不能确认的部分：
投稿人的身份、与乐团的关系及回复联系方式（仅用于核对，不默认公开）：

如果提供人数、届数等会变化的数据，请注明统计时点。
乐团公开联系入口请使用机构账号，不必附团员私人 QQ、手机或内部名单。
请确认有权分享所提交的文字与照片，并说明允许本站公开展示的范围。
提交后由维护者人工核对；发送邮件不会自动发布网页。
'''


def require(condition, message):
    if not condition:
        raise ValueError(message)


def checked_url(value, *, image=False):
    require(isinstance(value, str), 'URL must be text')
    if image:
        require(bool(re.fullmatch(r'/assets/images/music/[a-z0-9-]+\.webp', value)), f'Unexpected image path: {value}')
        return value
    if value.startswith('/#'):
        require(bool(re.fullmatch(r'/#[a-z0-9-]+', value)), f'Unexpected source anchor: {value}')
        return value
    if value == '#sources':
        return value
    parsed = urlparse(value)
    require(parsed.scheme == 'https' and (parsed.hostname in {'www.bilibili.com', 'space.bilibili.com', 'mp.weixin.qq.com', 'taitai2025.github.io', 'www.nwpu.edu.cn', 'ysjyzx.nwpu.edu.cn', 'www.ustcif.org.cn'} or (parsed.hostname or '').endswith('.ustc.edu.cn')), f'Unexpected source URL: {value}')
    require(not parsed.username and not parsed.password and not parsed.port, f'Unexpected URL authority: {value}')
    if parsed.hostname == 'taitai2025.github.io':
        require(bool(re.fullmatch(r'/assets/documents/(?:honors/)?[a-z0-9-]+\.pdf', parsed.path)), f'Unexpected public document: {value}')
        require(not parsed.query and (not parsed.fragment or bool(re.fullmatch(r'page=[1-9][0-9]*', parsed.fragment))), f'Unexpected document selector: {value}')
    return value


def load_data(path=DATA, *, check_assets=True):
    data = json.loads(Path(path).read_text(encoding='utf-8'))
    require(data.get('schemaVersion') == 1, 'Unsupported showcase schema')
    entries = data.get('orchestras')
    require(isinstance(entries, list) and entries, 'Showcase requires at least one real orchestra')
    slugs = set()
    home_ids = set(re.findall(r'\bid="([^"]+)"', (ROOT / 'index.html').read_text(encoding='utf-8'))) if check_assets else set()
    for entry in entries:
        slug = entry.get('slug', '')
        require(bool(re.fullmatch(r'[a-z0-9]+(?:-[a-z0-9]+)*', slug)) and slug not in slugs, 'Invalid or duplicate orchestra slug')
        slugs.add(slug)
        for field in ('name', 'shortName', 'university', 'country', 'countryCode', 'city', 'province', 'summary'):
            require(isinstance(entry.get(field), str) and entry[field].strip(), f'{slug}: missing {field}')
        if entry.get('founded'):
            require(bool(re.fullmatch(r'\d{4}(?:-(?:0[1-9]|1[0-2]))?', entry['founded'])), f'{slug}: invalid founding date')
            require(entry.get('foundedLabel'), f'{slug}: missing founding date label')
        for field in ('englishName', 'nickname'):
            require(entry.get(field) is None or isinstance(entry[field], str), f'{slug}: invalid optional {field}')
        require(entry.get('intro') and entry.get('sections') and entry.get('life') and entry.get('timeline'), f'{slug}: incomplete introduction')
        require(len(entry.get('gallery', [])) >= 2, f'{slug}: gallery needs at least two documented images')
        for photo in [entry['hero'], entry['cover'], *entry['gallery']]:
            checked_url(photo['src'], image=True)
            checked_url(photo['sourceUrl'])
            for key in ('alt', 'caption', 'dateLabel'):
                require(isinstance(photo.get(key), str) and photo[key].strip(), f'{slug}: photo missing {key}')
            require(all(isinstance(photo.get(key), int) and photo[key] > 0 for key in ('width', 'height')), f'{slug}: invalid image dimensions')
            if check_assets:
                require((ROOT / photo['src'].lstrip('/')).is_file(), f'Missing image: {photo["src"]}')
                if photo['sourceUrl'].startswith('/#'):
                    require(photo['sourceUrl'][2:] in home_ids, f'Missing photo source anchor: {photo["sourceUrl"]}')
            if photo['sourceUrl'] == '#sources':
                require(entry.get('sources', {}).get('submission'), f'{slug}: submitted image needs provenance')
        require(len({photo['src'] for photo in entry['gallery']}) == len(entry['gallery']), f'{slug}: duplicate gallery image')
        sequence = entry.get('heroSequence', [entry['hero']['src']])
        photo_sources = {photo['src'] for photo in [entry['hero'], entry['cover'], *entry['gallery']]}
        require(isinstance(sequence, list) and 1 <= len(sequence) <= 4 and len(set(sequence)) == len(sequence), f'{slug}: invalid hero photo sequence')
        require(all(src in photo_sources for src in sequence) and sequence[0] == entry['hero']['src'], f'{slug}: hero sequence must use documented photos and start with the hero')
        for photo in [entry['hero'], entry['cover'], *entry['gallery']]:
            require(photo.get('fit', 'cover') in {'cover', 'contain'}, f'{slug}: invalid photo fit')
            if photo.get('objectPosition'):
                require(bool(re.fullmatch(r'(?:100|[0-9]{1,2})% (?:100|[0-9]{1,2})%', photo['objectPosition'])), f'{slug}: invalid photo focal position')
        urls = set()
        for video in entry.get('videos', []):
            checked_url(video['url'])
            require(bool(re.fullmatch(r'https://www\.bilibili\.com/video/BV[0-9A-Za-z]{10}/', video['url'])), f'{slug}: invalid Bilibili video URL')
            require(video['url'] not in urls, f'{slug}: duplicate performance')
            urls.add(video['url'])
            require(isinstance(video['year'], int) and 2000 <= video['year'] <= 2100 and video['title'] and video['kind'], f'{slug}: incomplete performance')
        require(urls, f'{slug}: no documented performances')
        sources = entry.get('sources', {})
        require(sources.get('article') or sources.get('submission'), f'{slug}: missing primary introduction source')
        for key in ('article', 'officialBilibili', 'imageArchive', 'institution'):
            if sources.get(key):
                checked_url(sources[key]['url'])
                require(sources[key].get('label'), f'{slug}: missing {key} label')
        if sources.get('article'):
            require('publicationDate' in sources['article'], f'{slug}: source date must be explicit, including null when unknown')
        if sources.get('submission'):
            require(all(sources['submission'].get(key) for key in ('label', 'dateLabel', 'textCredit', 'imageCredit', 'displayNote')), f'{slug}: incomplete submission provenance')
        reference_ids = set()
        for reference in sources.get('references', []):
            require(reference.get('id') and reference['id'] not in reference_ids and reference.get('label'), f'{slug}: invalid source reference')
            reference_ids.add(reference['id'])
            checked_url(reference['url'])
            require('publicationDate' in reference, f'{slug}: missing reference date')
        for key, document in entry.get('documents', {}).items():
            checked_url(document['url'])
            require(document.get('title') and document.get('description'), f'{slug}: incomplete document {key}')
            require(isinstance(document.get('pages'), int) and document['pages'] > 0, f'{slug}: invalid document page count')
            require(bool(re.fullmatch(r'[a-f0-9]{64}', document.get('sha256', ''))), f'{slug}: missing document fingerprint')
        for record in entry.get('yearbook', []):
            require(all(record.get(key) for key in ('dateLabel', 'title', 'copy', 'document', 'sourceLabel')), f'{slug}: incomplete annual record')
            require(record['document'] in entry.get('documents', {}), f'{slug}: annual record missing evidence')
            require(isinstance(record.get('page'), int) and 1 <= record['page'] <= entry['documents'][record['document']]['pages'], f'{slug}: invalid evidence page')
        for record in entry.get('honors', []):
            require(record.get('title') and record.get('copy') and record.get('document') in entry.get('documents', {}), f'{slug}: incomplete honor evidence')
        timeline_ids = [record['id'] for record in entry['timeline'] if 'id' in record]
        require(len(timeline_ids) == len(set(timeline_ids)) and
                all(re.fullmatch(r'event-[a-z0-9]+(?:-[a-z0-9]+)*', value) for value in timeline_ids),
                f'{slug}: invalid or duplicate timeline anchor')
        for record in entry['timeline']:
            require(record.get('source') in {key for key in ('article', 'submission') if sources.get(key)} | {'anniversary', *entry.get('documents', {}), *reference_ids}, f'{slug}: unknown timeline source')
        require(sources.get('note') and sources.get('outlook'), f'{slug}: incomplete source notes')
        if 'updatedAt' in entry:
            require(bool(re.fullmatch(r'\d{4}-\d{2}-\d{2}', entry['updatedAt'])), f'{slug}: invalid update date')
        archive = orchestra_archive.load_archive(slug, check_assets=check_assets)
        if archive:
            entry['_archive'] = archive
    return entries


def e(value):
    return escape(str(value), quote=True)


def link(url, label, cls='', *, external=False):
    extra = ' target="_blank" rel="noopener noreferrer"' if external else ''
    class_attr = f' class="{e(cls)}"' if cls else ''
    return f'<a href="{e(url)}"{class_attr}{extra}>{e(label)}</a>'


def photo_html(photo, *, eager=False, deferred=False, extra_class=''):
    source_attribute = 'data-photo-src' if deferred else 'src'
    load = 'loading="eager" fetchpriority="high"' if eager else 'loading="lazy"'
    presentation = []
    if photo.get('objectPosition'):
        presentation.append('--orch-photo-position:' + photo['objectPosition'])
    if photo.get('fit'):
        presentation.append('--orch-photo-fit:' + photo['fit'])
    position = f' style="{e(";".join(presentation))}"' if presentation else ''
    return f'<img class="{e(extra_class)}" {source_attribute}="{e(photo["src"])}" width="{photo["width"]}" height="{photo["height"]}" alt="{e(photo["alt"])}"{position} {load} decoding="async">'


def hero_photos(item):
    photos = {photo['src']: photo for photo in [*item['gallery'], item['cover'], item['hero']]}
    return [photos[src] for src in item.get('heroSequence', [item['hero']['src']])]


def photo_story_html(selections, *, identifier, label, extra_class=''):
    """A static first photograph, enhanced into a slow, fully controlled dissolve.

    Each selection retains the original caption/date/source. Further photos are
    already available in each orchestra's ordinary gallery without JavaScript.
    """
    if len(selections) == 1 and extra_class == 'orchestra-hero-photo':
        item, photo = selections[0]
        credit = link(photo['sourceUrl'], '照片出处')
        date = f' · {e(photo["dateLabel"])}' if photo['dateLabel'] else ''
        return (f'<div class="orchestra-photo-story orchestra-hero-photo" id="photographs"><figure class="folio-print">'
                f'<a href="{e(photo["src"])}" aria-label="查看原图，{e(photo["caption"])}">{photo_html(photo, eager=True)}</a>'
                f'<figcaption><span>{e(photo["caption"])}{date}</span><span>{credit}'
                f'<a href="{e(photo["src"])}" target="_blank" rel="noopener noreferrer">原图 ↗</a></span>'
                '</figcaption></figure></div>')
    frames = []
    count = len(selections)
    for index, (item, photo) in enumerate(selections):
        route = DIRECTORY + item['slug'] + '/'
        source = route + '#sources' if photo['sourceUrl'] == '#sources' else photo['sourceUrl']
        hidden = '' if index == 0 else ' hidden aria-hidden="true" inert'
        cover = identifier == 'campus-home-photos'
        caption = ('<span class="orchestra-feature-caption" data-photo-caption>'
                   + e(photo['caption']) + '</span>')
        if cover:
            caption = caption.replace('orchestra-feature-caption', 'orchestra-feature-caption sr-only')
        credit = '照片出处' if cover else photo.get('sourceLabel', '图像出处')
        frames.append(f'''<figure data-ensemble="{e(item['slug'])}" class="orchestra-feature-frame{' is-current' if index == 0 else ''}" data-photo-frame role="group" aria-roledescription="幻灯片" aria-label="第 {index + 1} 张，共 {count} 张"{hidden}>
        {photo_html(photo, eager=index == 0, deferred=index > 0)}<figcaption><div><span class="orchestra-feature-owner">{link(route, item['shortName'])}</span>{caption}<span class="orchestra-feature-date">{e(photo['dateLabel'])}</span></div>{link(source, credit, 'orchestra-feature-source')}</figcaption></figure>''')
    return f'''<div class="orchestra-photo-story {e(extra_class)}" data-photo-story data-photo-interval="10000" role="region" aria-roledescription="图片轮播" aria-label="{e(label)}">
    <p class="sr-only" id="{identifier}-help">照片缓慢淡入切换。可暂停或手动选择；键盘聚焦图片区域后可按左右方向键、Home、End。键盘操作后自动切换暂停；减少动态效果时仅手动切换。</p>
    <div class="orchestra-photo-stack" id="{identifier}" data-photo-stack tabindex="0" aria-describedby="{identifier}-help">{''.join(frames)}</div>
    <div class="orchestra-photo-controls" data-photo-controls hidden><button type="button" data-photo-toggle aria-controls="{identifier}">暂停自动切换</button><div class="orchestra-photo-nav"><button type="button" data-photo-prev aria-controls="{identifier}" aria-label="上一张照片">←</button><span class="orchestra-photo-count" data-photo-count aria-live="off">1 / {count}</span><button type="button" data-photo-next aria-controls="{identifier}" aria-label="下一张照片">→</button></div></div>
    <p class="sr-only" data-photo-announcement role="status" aria-live="polite" aria-atomic="true"></p></div>'''


def external_button(url, text, *, primary=False):
    cls = 'button primary' if primary else 'button'
    return f'<a href="{e(url)}" class="{cls}" target="_blank" rel="noopener noreferrer">{e(text)} <span aria-hidden="true">↗</span><span class="sr-only">（在新窗口打开）</span></a>'


def breadcrumbs(brand, items):
    links = ''
    for label, url in [(brand, '/scores/'), *items]:
        links += '<li>' + (link(url, label) if url else f'<span aria-current="page">{e(label)}</span>') + '</li>'
    return f'<nav class="orchestra-breadcrumbs" aria-label="面包屑"><ol>{links}</ol></nav>'


def breadcrumb_schema(base, brand, items):
    return {'@type': 'BreadcrumbList', 'itemListElement': [
        {'@type': 'ListItem', 'position': n, 'name': name, 'item': base + route}
        for n, (name, route) in enumerate([(brand, '/scores/'), *items], 1)
    ]}


def emit(api, route, title, description, body, schema, photo):
    script_version = sha256((ROOT / SCRIPT.lstrip('/')).read_bytes()).hexdigest()[:12]
    style_version = sha256((ROOT / STYLE.lstrip('/')).read_bytes()).hexdigest()[:12]
    api.output(route, title, description, body, active=DIRECTORY, script=f'{SCRIPT}?v={script_version}', schema=schema,styles=(orchestra_contributions.asset_url(),) if route.count('/')<=4 else ())
    path = api.REPO / route.strip('/') / 'index.html'
    head = f'<link rel="stylesheet" href="{STYLE}?v={style_version}">'
    if photo:
        photo_url = api.BASE + photo['src'] if photo['src'].startswith('/') else photo['src']
        head += f'<meta property="og:image" content="{e(photo_url)}"><meta property="og:image:alt" content="{e(photo["alt"])}"><meta property="og:image:width" content="{photo["width"]}"><meta property="og:image:height" content="{photo["height"]}"><meta name="twitter:card" content="summary_large_image">'
    else:
        head += '<meta name="twitter:card" content="summary">'
    if route.startswith(DIRECTORY + 'ustc-nmou/'):
        for filename in ('archive.css', 'archive.js'):
            asset = '/scores/orchestras/' + filename
            file = ROOT / asset.lstrip('/')
            if file.exists():
                version = sha256(file.read_bytes()).hexdigest()[:12]
                head += f'<link rel="stylesheet" href="{asset}?v={version}">' if filename.endswith('.css') else f'<script src="{asset}?v={version}" defer></script>'
    folio = '/scores/orchestras/folio.css'
    version = sha256((ROOT / folio.lstrip('/')).read_bytes()).hexdigest()[:12]
    head += f'<link rel="stylesheet" href="{folio}?v={version}">'
    html = path.read_text(encoding='utf-8').replace(api.shared_styles(), head + api.shared_styles(), 1)
    path.write_text(html, encoding='utf-8',newline='\n')


def contribution_panel(*, compact=False):
    pilot=bool(json.loads(DATA.read_text(encoding='utf-8')).get('pilotOnly'))
    title='补充本团资料' if pilot else '分享你们的乐团'
    intro='已收录乐团的成员可补充本团介绍、演出和节目资料，由维护者核对后更新。' if pilot else '欢迎世界各地的高校民族乐团分享自己的故事，提交的资料经核对后收录。'
    requirements = '' if compact else '''<ol class="orchestra-intake-list">
    <li><span>01</span><div><h3>乐团简介和出处</h3><p>请注明正式名称、所属高校、所在城市、成立时间及日常活动。</p></div></li>
    <li><span>02</span><div><h3>演出与排练照片</h3><p>演出、排练或校园生活均可。说明图注、时间、出处及可公开展示的范围。</p></div></li>
    <li><span>03</span><div><h3>乐团主页与录像</h3><p>乐团官方页面与音乐会视频，帮助读者找到后续活动与公开联系渠道。</p></div></li>
    </ol>'''
    return f'''<section class="orchestra-contribute" id="contribute" aria-labelledby="contribute-title"><div class="shell">
    <div class="orchestra-section-heading"><div><h2 id="contribute-title">{title}</h2></div><p>{intro}</p></div>{requirements}
    <div class="actions"><a class="button primary" href="{CONTACT}">提交乐团资料</a><a class="button" href="{e(INTAKE_MAILTO)}">通过邮箱投稿</a><a class="button" href="{DIRECTORY}intake-template.txt" download>下载资料模板</a><a class="button" href="{DIRECTORY}contribution-guide.md">资料征集说明</a><a class="button" href="/scores/campus-events/">查看各校演出</a></div>
    <p class="orchestra-fine">投稿页可以查资料清单、准备邮件草稿，也附有微信和 QQ 联系方式。填好模板后，可将介绍和照片发至 <a href="{e(INTAKE_MAILTO)}">{e(INTAKE_EMAIL)}</a>，也可通过微信或 QQ 发送。</p></div></section>'''


def card_top(number, country, city):
    return f'<div class="orchestra-card-top"><span class="orchestra-number">{number:02d}</span><span>{e(country)} · {e(city)}</span></div>'


def name_search_values(names):
    return e(json.dumps([name for name in names if name], ensure_ascii=False))


def contribution_cover(record):
    return next((item for item in record['media'] if item['id'] == record['profile'].get('coverMediaId')), None)


def contribution_short_name(profile):
    return next(iter(profile.get('aliases', [])), profile['name'])


def contribution_photo(slug, record, media):
    if not media or media['kind'] != 'photo' or not media['publicDisplayApproved'] or not all(media.get(k) for k in ('width', 'height')):
        return None
    event = next((event for event in record['events'] if event['id'] in media['eventIds']), None)
    return {'src': orchestra_contributions.media_url(slug, media), 'caption': media['caption'],
            'alt': media['caption'], 'width': media['width'], 'height': media['height'],
            'fit': 'contain', 'sourceUrl': orchestra_contributions.media_note_href(slug, media), 'sourceLabel': '图片来源与说明',
            'dateLabel': event['dateLabel'] if event else ''}


def ensemble_photographs(entries, additions, photo_key):
    selections = [(item, item[photo_key]) for item in entries]
    for slug, record in additions.items():
        photo = contribution_photo(slug, record, contribution_cover(record))
        if photo:
            selections.append(({'slug': slug, 'shortName': contribution_short_name(record['profile'])}, photo))
    return selections


def image_link_name(name, short_name):
    # Name the pictured ensemble and include the visible abbreviated label.
    return e('走进' + name if short_name in name else f'{short_name}，走进{name}')


def contribution_card(slug, record, country_codes, number):
    profile = record['profile']
    route = DIRECTORY + slug + '/'
    search = ' '.join([profile[key] for key in ('name','university','country','city')] + profile.get('aliases',[]))
    country = country_codes.get(profile['country'],profile['country'])
    cover = contribution_cover(record)
    short_name = contribution_short_name(profile)
    image, credit = '', ''
    variant = ' orchestra-directory-card-text'
    if cover:
        src = orchestra_contributions.media_url(slug,cover)
        dimensions = ''
        if all(type(cover.get(key)) is int and 0<cover[key]<=10000 for key in ('width','height')):
            dimensions = f' width="{cover["width"]}" height="{cover["height"]}"'
        image = f'<a href="{route}" class="orchestra-card-image" aria-label="{image_link_name(profile["name"], short_name)}"><img src="{e(src)}" alt="{e(cover["caption"])}"{dimensions} loading="lazy" decoding="async"><span class="orchestra-image-label">{e(short_name)} <span aria-hidden="true">↗</span></span></a>'
        credit = f'<p class="orchestra-card-fact">照片 {link(cover["sourceUrl"],cover["credit"])}</p>'
        variant = ''
    founded = f'<p class="orchestra-founded">始于 {e(profile["founded"])} 年</p>' if profile.get('founded') else ''
    names = name_search_values([profile['name'], profile['university'], *profile.get('aliases', [])])
    return f'''<article class="orchestra-directory-card{variant}" data-showcase-entry data-search="{e(search)}" data-exact-names="{names}" data-country="{e(country)}">
        {image}<div class="orchestra-card-copy">{card_top(number, profile['country'], profile['city'])}
        <h3>{link(route,profile['name'])}</h3>{founded}<p>{e(profile['summary'])}</p>{credit}
        <a href="{route}" class="orchestra-story-link">走进 {e(short_name)}<span aria-hidden="true">→</span></a></div></article>'''


def directory_body(brand, entries, additions=None, *, pilot=False):
    additions = additions or {}
    total = len(entries) + len(additions)
    enrollment = f'当前收录 {total} 支乐团'
    empty_hint='试试学校简称、城市或英文缩写。' if pilot else '试试学校简称、城市或英文缩写，也欢迎补充尚未收录的高校乐团。'
    country_codes = {item['country']: item['countryCode'] for item in entries}
    for record in additions.values():
        country = record['profile']['country']
        country_codes.setdefault(country,country)
    countries = sorted((code,country) for country,code in country_codes.items())
    options = ''.join(f'<option value="{e(code)}">{e(name)}</option>' for code, name in countries)
    cards = []
    for n, item in enumerate(entries, 1):
        route = DIRECTORY + item['slug'] + '/'
        search = ' '.join([item['name'], item.get('englishName') or '', item['shortName'], item.get('nickname') or '', item['university'], item['country'], item['province'], item['city'], *item.get('aliases', [])])
        english = f'<p class="orchestra-english" lang="en">{e(item["englishName"])}</p>' if item.get('englishName') else ''
        founding = f'始于 {e(item["foundedLabel"])} <span aria-hidden="true">·</span> ' if item.get('founded') else ''
        group_type = e(item.get('groupType', '高校学生民族乐团'))
        names = name_search_values([item['name'], item['university'], item['shortName'], item.get('nickname'), item.get('englishName'), *item.get('aliases', [])])
        cards.append(f'''<article class="orchestra-directory-card" data-showcase-entry data-search="{e(search)}" data-exact-names="{names}" data-country="{e(item['countryCode'])}">
        <a href="{route}" class="orchestra-card-image" aria-label="{image_link_name(item['name'], item['shortName'])}">{photo_html(item['hero'])}<span class="orchestra-image-label">{e(item['shortName'])} <span aria-hidden="true">↗</span></span></a>
        <div class="orchestra-card-copy">{card_top(n, item['country'], item['city'])}<h3>{link(route, item['name'])}</h3>{english}<p>{e(item['summary'])}</p><p class="orchestra-card-fact">{founding}{group_type}</p><a href="{route}" class="orchestra-story-link">走进 {e(item['shortName'])}<span aria-hidden="true">→</span></a></div></article>''')
    cards.extend(contribution_card(slug, record, country_codes, number)
                 for number, (slug, record) in enumerate(additions.items(), len(cards)+1))
    photo_selections = ensemble_photographs(entries, additions, 'cover')
    return f'''<div class="orchestra-showcase">
    <section class="orchestra-directory-hero"><div class="shell orchestra-directory-intro"><div>
    {breadcrumbs(brand, [('高校乐团', '')])}<h1>高校乐团</h1>
    <p class="orchestra-collection-note">{enrollment}</p>
    <p class="orchestra-lede">每所学校都有自己的曲目和排练传统。在这里读乐团的故事，翻看演出照片和历年节目单。</p>
    <div class="actions"><a href="#orchestra-list" class="orchestra-inline-link">查找乐团 ↓</a><a href="/scores/campus-events/" class="orchestra-inline-link">校园演出 ↗</a><a href="#contribute" class="orchestra-inline-link">补充资料</a></div></div>
    {photo_story_html(photo_selections, identifier='directory-photographs', label='高校乐团舞台精选', extra_class='orchestra-directory-photo')}</div></section>
    <section class="shell orchestra-section" id="orchestra-list" aria-labelledby="orchestra-list-title" data-showcase-filter data-query-key="q" data-facet-key="country" data-unit="支乐团">
    <h2 id="orchestra-list-title">乐团名录</h2>
    <form class="orchestra-filter" hidden data-showcase-form role="search" aria-label="筛选高校乐团"><label class="orchestra-search">搜索乐团或学校<input type="search" maxlength="180" name="q" data-showcase-search placeholder="乐团、学校、简称或城市"></label><label>国家或地区<select name="country" data-showcase-select><option value="">全部已收录地区</option>{options}</select></label><button type="reset" class="button">清除筛选</button></form>
    <p class="orchestra-filter-status" role="status" aria-live="polite" data-showcase-status>当前收录 {total} 支乐团</p><div class="orchestra-directory-list">{''.join(cards)}</div>
    <div class="orchestra-empty" data-showcase-empty hidden><h3>还没有匹配的乐团</h3><p>{empty_hint}</p><div class="actions"><button type="button" class="button" data-showcase-reset>清除筛选</button></div></div>
    <noscript><p class="orchestra-fine">全部已收录乐团已列在此页；启用 JavaScript 后可使用搜索筛选。</p></noscript></section>
    {contribution_panel()}</div>'''


def gallery_html(item):
    photos = item['gallery']
    slides = []
    dots = []
    track_id = item['slug'] + '-photos'
    for index, photo in enumerate(photos):
        number = index + 1
        slides.append(f'''<figure class="orchestra-gallery-slide" role="group" aria-roledescription="幻灯片" aria-label="第 {number} 张，共 {len(photos)} 张" data-gallery-slide>
        <a class="orchestra-gallery-image" href="{e(photo['src'])}" target="_blank" rel="noopener noreferrer" aria-label="查看原图：{e(photo['caption'])}（新窗口）">{photo_html(photo)}<span hidden class="orchestra-image-error" data-image-error>图片暂时无法加载，仍可阅读下方图注。</span><span class="orchestra-view-image" aria-hidden="true">查看原图 ↗</span></a>
        <figcaption><div><span class="orchestra-photo-date">{e(photo['dateLabel'])}</span><h3>{e(photo['caption'])}</h3></div><a href="{e(photo['sourceUrl'])}" class="orchestra-photo-source">{e(photo.get('sourceLabel', '图像记录'))} <span aria-hidden="true">↗</span></a></figcaption></figure>''')
        dots.append(f'<button type="button" data-gallery-to="{index}" aria-controls="{track_id}" aria-label="转到第 {number} 张：{e(photo["caption"])}"><span>{number:02d}</span></button>')
    return f'''<section class="orchestra-gallery-section" id="photographs" aria-labelledby="photographs-title"><div class="shell">
    <div class="orchestra-section-heading"><div><p class="eyebrow">舞台 · 排练 · 校园</p><h2 id="photographs-title">{e(item.get('galleryTitle', '活动相册'))}</h2></div><p>一场演出之前，是一次次练习与相聚。<br>横向滑动浏览，或点开照片查看原图。</p></div>
    <div class="orchestra-gallery" data-orchestra-gallery role="region" aria-roledescription="图片轮播" aria-label="{e(item['shortName'])} 影像记录">
    <p class="sr-only" id="{track_id}-help">焦点落在相册时，可以用左右方向键翻看照片。Home 回到第一张，End 跳到最后一张。</p>
    <div class="orchestra-gallery-track" id="{track_id}" tabindex="0" aria-label="乐团照片列表" aria-describedby="{track_id}-help" data-gallery-track>{''.join(slides)}</div>
    <div class="orchestra-gallery-controls" hidden data-gallery-controls><div class="orchestra-gallery-arrows"><button type="button" data-gallery-prev aria-controls="{track_id}" aria-label="上一张照片"><span aria-hidden="true">←</span></button><button type="button" data-gallery-next aria-controls="{track_id}" aria-label="下一张照片"><span aria-hidden="true">→</span></button></div><div class="orchestra-gallery-dots" aria-label="选择照片">{''.join(dots)}</div><p class="orchestra-gallery-status" data-gallery-status role="status" aria-live="polite" aria-atomic="true">1 / {len(photos)}</p></div></div>
    <p class="orchestra-fine">{e(item.get('galleryNote', '图注与日期来自原有活动记录。照片未标日期时保留说明；点击“图像记录”可回到原出处。'))}</p></div></section>'''


def videos_html(item):
    years = sorted({video['year'] for video in item['videos']}, reverse=True)
    options = ''.join(f'<option value="{year}">{year} 年</option>' for year in years)
    cards = []
    for video in item['videos']:
        search = ' '.join([str(video['year']), video['title'], video['kind'], item['shortName'], item['name']])
        note = f'<p class="orchestra-video-note">{e(video["note"])}</p>' if video.get('note') else ''
        cards.append(f'''<article class="orchestra-video" data-showcase-entry data-search="{e(search)}" data-year="{video['year']}"><div class="orchestra-video-top"><span class="orchestra-video-year">{video['year']}</span><span class="orchestra-video-kind">{e(video['kind'])}</span></div><h3><a href="{e(video['url'])}" target="_blank" rel="noopener noreferrer">{e(video['title'])}<span class="sr-only">，音乐会标示年份 {video['year']}，在 B 站新窗口观看</span></a></h3>{note}<p><span class="orchestra-play" aria-hidden="true">▷</span> 在 B 站观看 <span aria-hidden="true">↗</span></p></article>''')
    official = item['sources'].get('officialBilibili')
    official_button = external_button(official['url'], '前往 ' + official['label']) if official else ''
    return f'''<section class="shell orchestra-section" id="performances" aria-labelledby="performances-title" data-showcase-filter data-query-key="vq" data-facet-key="year" data-unit="场演出">
    <div class="orchestra-section-heading"><div><p class="eyebrow">从一场音乐会开始听</p><h2 id="performances-title">演出回看</h2></div><div><p>音乐会记录与精选演出片段，<br>按年份寻找一段想听的声音。</p>{official_button}</div></div>
    <form class="orchestra-filter" hidden data-showcase-form role="search" aria-label="筛选音乐会"><label class="orchestra-search">搜索音乐会<input type="search" name="vq" maxlength="180" data-showcase-search placeholder="音乐会名称、曲目或演出类型"></label><label>音乐会年份<select name="year" data-showcase-select><option value="">全部年份</option>{options}</select></label><button type="reset" class="button">清除筛选</button></form>
    <p class="orchestra-filter-status" data-showcase-status role="status" aria-live="polite">已整理 {len(item['videos'])} 场演出链接</p><div class="orchestra-video-grid">{''.join(cards)}</div><div class="orchestra-empty" data-showcase-empty hidden><h3>还没有匹配的演出</h3><p>试试更短的音乐会名称，或切换为全部年份。</p><button type="button" class="button" data-showcase-reset>清除筛选</button></div>
    <p class="orchestra-fine">{e(item.get('videoNote', '这里汇集了目前查到的部分公开演出视频。点击链接可在 B 站新窗口打开原视频。'))}</p></section>'''


def yearbook_html(item):
    if not item.get('yearbook'):
        return ''
    documents = item['documents']
    records = []
    for record in item['yearbook']:
        url = documents[record['document']]['url'] + '#page=' + str(record['page'])
        records.append(f'''<article class="orchestra-yearbook-card"><p class="orchestra-record-date">{e(record['dateLabel'])}</p><h3>{e(record['title'])}</h3><p>{e(record['copy'])}</p>{link(url, record['sourceLabel'], 'orchestra-record-source', external=True)}</article>''')
    honors = ''.join(f'''<article class="orchestra-honor"><p class="eyebrow">团队荣誉</p><h3>{e(record['title'])}</h3><p>{e(record['copy'])}</p>{link(documents[record['document']]['url'], '查看获奖名单节选（PDF）', 'orchestra-record-source', external=True)}</article>''' for record in item.get('honors', []))
    readings = ''.join(f'''<li><a href="{e(doc['url'])}" target="_blank" rel="noopener noreferrer"><strong>{e(doc['title'])}</strong><span>{e(doc['description'])}</span><small>PDF · {doc['pages']} 页 · {e(doc['sizeLabel'])}</small></a></li>''' for doc in documents.values() if doc.get('reading'))
    return f'''<section class="shell orchestra-section orchestra-yearbook" id="yearbook" aria-labelledby="yearbook-title">
    <div class="orchestra-section-heading"><div><p class="eyebrow">2025—2026 学年 · 活动档案</p><h2 id="yearbook-title">舞台之外，国乐也在生长。</h2></div><p>从年度工作总结中选取已发生的活动，<br>让演出、教学与社区服务留下可以回看的记录。</p></div>
    <div class="orchestra-yearbook-grid">{''.join(records)}</div>
    <div class="orchestra-archive-grid"><div>{honors}</div><aside class="orchestra-reading" aria-labelledby="orchestra-reading-title"><h3 id="orchestra-reading-title">把经验留下来</h3><p>了解学生乐团怎样准备演出、开展教学与积累年度工作。</p><ul>{readings}</ul></aside></div>
    <p class="orchestra-fine">活动摘自 2026 年 5 月 8 日工作总结；教学资料为既有公开版本，包含相应学年的课程计划与实践记录。课程安排、负责人和招新信息请以乐团最新发布为准。</p></section>'''


def record_source(item, key):
    """Resolve a dated record to its public evidence or submission notes."""
    sources = item['sources']
    if key == 'submission':
        return '#sources', '投稿资料与日期说明'
    if key == 'article':
        return sources['article']['url'], '查看介绍原文 ↗'
    if key == 'anniversary':
        return next(video['url'] for video in item['videos'] if video['title'] == '岁影辰辉'), '查看纪念演出 ↗'
    if key in item.get('documents', {}):
        return item['documents'][key]['url'], '查看公开资料 ↗'
    reference = next(reference for reference in sources.get('references', []) if reference['id'] == key)
    return reference['url'], '查看学校报道 ↗'


def source_section_html(item):
    sources = item['sources']
    article = sources.get('article')
    submission = sources.get('submission')
    primary = sources.get('officialBilibili') or sources.get('institution')
    actions = external_button(primary['url'], primary['label'], primary=True) if primary else ''
    if article:
        actions += external_button(article['url'], '阅读乐团介绍原文')
    details = []
    if article:
        details.append(('文字来源', link(article['url'], article['label'], external=True)))
        if article.get('editor'):
            details.append(('原稿编辑', e(article['editor'])))
        details.append(('原文发布日期', e(article['publicationDate'] or '尚未确认')))
    if submission:
        details.extend([
            ('文字来源', e(submission['textCredit'])),
            ('影像来源', e(submission['imageCredit'])),
            ('资料时点', e(submission['dateLabel'])),
            ('展示说明', e(submission['displayNote'])),
        ])
    if sources.get('imageArchive'):
        archive = sources['imageArchive']
        details.append(('图像记录', link(archive['url'], archive['label'])))
    details.append(('档案整理日期', e(item.get('updatedAt', ''))))
    details_html = ''.join(f'<dt>{e(label)}</dt><dd>{value}</dd>' for label, value in details)
    references = ''.join(f'<li>{link(reference["url"], reference["label"], external=True)}<span>{e(reference.get("publicationDate") or "发布日期未确认")}</span></li>' for reference in sources.get('references', []))
    references_html = f'<div class="orchestra-public-sources"><h3>学校报道与公开资料</h3><ul>{references}</ul></div>' if references else ''
    return f'''<section class="orchestra-source-section" id="sources" aria-labelledby="sources-title"><div class="shell orchestra-source-grid"><div><h2 id="sources-title">参与与来源</h2><p>{e(sources['outlook'])}</p><div class="actions">{actions}</div>{references_html}</div><aside class="orchestra-source-note"><h3>关于这份乐团档案</h3><p>{e(sources['note'])}</p><dl>{details_html}</dl><h3>一起补充乐团记录</h3>{orchestra_contributions.contribution_actions(item['slug'])}</aside></div></section>'''


def detail_body(brand, item):
    source = item['sources']
    archive = item.get('_archive')
    display_name = e(item['name'])
    if item['name'].startswith(item['university']):
        display_name = e(item['university']) + '<br>' + e(item['name'][len(item['university']):])
    story = ''.join(f'<p>{e(paragraph)}</p>' for paragraph in item['intro'])
    contribution_nav = '<a href="#member-contribution">本团更新</a>' if item.get('_contribution') and item['_contribution']['profile']['state']=='ready' else ''
    timeline = []
    for record in item['timeline']:
        url, label = record_source(item, record['source'])
        archive_id = record.get('id')
        target = f' id="{e(archive_id)}" style="scroll-margin-top:9rem"' if archive_id else ''
        programmes = ''
        if archive_id:
            query = urlencode({'orchestra':item['slug'], 'q':record['title']})
            programmes = link('/scores/repertoire-index/?' + query, '查看当场曲目', 'orchestra-source-link')
        timeline.append(f'<li{target}><span class="orchestra-timeline-date">{e(record["date"])}</span><h3>{e(record["title"])}</h3><p>{e(record["copy"])}</p>{link(url, label, "orchestra-source-link", external=url.startswith("https://"))}{programmes}</li>')
    if archive:
        timeline = []
        for record in archive['history']:
            if record['year'] not in {2002, 2003, 2018, 2023, 2025, 2026}:
                continue
            event_id = next(iter(record.get('eventIds', [])), None)
            url = orchestra_archive.route(item['slug'], event_id) if event_id else '#history'
            timeline.append(f'<li><span class="orchestra-timeline-date">{record["year"]}</span><h3>{e(record["title"])}</h3>{link(url, "查看这一年的记录", "orchestra-source-link")}</li>')
        timeline.append('<li><a class="orchestra-inline-link" href="#history">展开历年专场时间线</a></li>')
    sections = ''.join(f'<li><strong>{e(section["name"])}</strong><span>{e(section["line"])}</span></li>' for section in item['sections'])
    life = ''.join(f'<article><span class="orchestra-life-number">0{index}</span><p class="eyebrow">{e(record["label"])}</p><h3>{e(record["title"])}</h3><p>{e(record["copy"])}</p></article>' for index, record in enumerate(item['life'], 1))
    english = f'<p class="orchestra-detail-english" lang="en">{e(item["englishName"])}</p>' if item.get('englishName') else ''
    founding = f' · 始于 {e(item["foundedLabel"])}' if item.get('founded') else ''
    history_title = '乐团纪事' if archive else item.get('historyTitle') or '历年演出与活动'
    official = source.get('officialBilibili')
    official_button = external_button(official['url'], official['label']) if official else '<a class="button" href="#sources">了解资料出处</a>'
    archive_intro = (orchestra_archive.history_html(archive) + orchestra_archive.activities_html(archive) + orchestra_archive.programmes_html(archive) + '\n    ') if archive else ''
    archive_sources = (orchestra_archive.sources_html(archive) + '\n    ') if archive else ''
    return f'''<div class="orchestra-showcase">
    <section class="orchestra-detail-hero"><div class="shell">{breadcrumbs(brand, [('高校乐团', DIRECTORY), (item['shortName'], '')])}
    <div class="orchestra-heading-copy"><div class="orchestra-detail-title"><p class="eyebrow">{e(item['country'])} · {e(item['city'])}{founding}</p><h1>{display_name}</h1>{english}</div>
    <p class="orchestra-detail-lede">{e(item['summary'])}</p>
    <div class="actions"><a class="button orchestra-hero-button" href="#performances">演出回看 <span aria-hidden="true">↓</span></a>{official_button}</div></div>
    {photo_story_html([(item, photo) for photo in hero_photos(item)], identifier=item['slug'] + '-hero-photographs', label=item['shortName'] + ' 舞台与日常精选', extra_class='orchestra-hero-photo')}</div></section>
    <div class="orchestra-jump"><nav class="shell" aria-label="本页章节"><a href="#story">乐团故事</a>{contribution_nav}{'<a href="#history">历年专场</a><a href="#activities">活动档案</a><a href="#programmes">曲目记录</a><a href="#albums">活动相册</a>' if archive else '<a href="#highlights">历年演出</a>'}{'<a href="#yearbook">年度记录</a>' if item.get('yearbook') else ''}<a href="#photographs">精选照片</a><a href="#performances">演出回看</a><a href="#sources">参与与来源</a></nav></div>
    <section class="shell orchestra-section" id="story" aria-labelledby="story-title"><div class="orchestra-story-grid"><article class="orchestra-story-copy"><p class="eyebrow">认识 {e(item['shortName'])}</p><h2 id="story-title">乐团故事</h2>{story}<p class="orchestra-story-source">{link('#sources', '查看介绍与照片的资料出处', 'orchestra-inline-link')}</p><ul class="orchestra-voices" style="--voice-count:{len(item['sections'])}" aria-label="乐团声部">{sections}</ul></article><aside class="orchestra-history" id="highlights" aria-labelledby="history-title"><h2 id="history-title">{e(history_title)}</h2><ol>{''.join(timeline)}</ol></aside></div>
    <div class="orchestra-life-grid">{life}</div></section>
{orchestra_contributions.detail_section(item.get('_contribution'))}
    {archive_intro}{yearbook_html(item)}{gallery_html(item)}{orchestra_archive.albums_html(archive) if archive else ''}{videos_html(item)}
    {archive_sources}{source_section_html(item)}
    {contribution_panel(compact=True)}</div>'''


def emit_contribution_detail(api, slug, record):
    profile = record['profile']
    route = DIRECTORY + slug + '/'
    short_name = contribution_short_name(profile)
    name, university = profile['name'], profile['university']
    display_name = e(name)
    if name.startswith(university) and name != university:
        display_name = e(university) + '<br>' + e(name[len(university):])
    cover = contribution_cover(record)
    candidates = [cover] + [media for media in record['media'] if media is not cover]
    photos = [photo for media in candidates if (photo := contribution_photo(slug, record, media))]
    hero_photo = photos[0] if photos else None
    item = {'slug': slug, 'shortName': short_name}
    photo_story = photo_story_html(
        [(item, photo) for photo in photos[:3]], identifier=slug + '-hero-photographs',
        label=short_name + ' 演出照片', extra_class='orchestra-hero-photo',
    ) if photos else ''
    jump_links = [('#member-contribution', '乐团故事')]
    if record['events']:
        jump_links.append(('#performances', '历年演出'))
    if profile.get('honors'):
        jump_links.append(('#honors', '获奖记录'))
    if len(photos) > 1:
        jump_links.append(('#photographs', '活动相册'))
    if profile.get('videoLinks'):
        jump_links.append(('#videos', '演出回看'))
    jump_links.append(('#sources', '参与与来源'))
    primary, label = jump_links[1] if record['events'] else jump_links[0]
    gallery = gallery_html({
        **item, 'gallery': photos, 'galleryTitle': '活动相册',
        'galleryNote': '按照片查看日期与出处。',
    }) if len(photos) > 1 else ''
    nav = ''.join(link(href, title) for href, title in jump_links)
    crumbs = [('高校乐团', DIRECTORY), (short_name, '')]
    founded = f' · 始于 {e(profile["founded"])} 年' if profile.get('founded') else ''
    body = f"""<div class="orchestra-showcase">
    <section class="orchestra-detail-hero"><div class="shell">{breadcrumbs(api.TITLE, crumbs)}
    <div class="orchestra-heading-copy"><div class="orchestra-detail-title"><p class="eyebrow">{e(profile['country'])} · {e(profile['city'])}{founded}</p><h1>{display_name}</h1></div>
    <p class="orchestra-detail-lede">{e(profile['summary'])}</p>
    <div class="actions"><a class="button orchestra-hero-button" href="{primary}">{e(label)} <span aria-hidden="true">↓</span></a>{link('#sources', '资料出处', 'button')}</div></div>
    {photo_story}</div></section>
    <div class="orchestra-jump"><nav class="shell" aria-label="本页章节">{nav}</nav></div>
    {orchestra_contributions.detail_section(record, include_summary=False, standalone=True, gallery=gallery)}</div>"""
    canonical = api.BASE + route
    group_id = canonical + '#orchestra'
    page = {'@type': 'WebPage', 'url': canonical, 'name': name + '｜' + api.TITLE, 'description': profile['summary'],
            'inLanguage': 'zh-CN', 'mainEntity': {'@id': group_id}}
    group = {'@type': 'MusicGroup', '@id': group_id, 'url': canonical, 'name': name,
             'description': profile['summary'], 'genre': '中国民族音乐',
             'memberOf': {'@type': 'CollegeOrUniversity', 'name': university}}
    if profile.get('founded'):
        group['foundingDate'] = profile['founded']
    page['citation'] = [{'@type': 'CreativeWork', 'name': source['label'], 'url': source['url']}
                        for source in profile['sourceLinks']]
    if profile.get('aliases'):
        group['alternateName'] = profile['aliases']
    if hero_photo:
        src = hero_photo['src']
        image_url = api.BASE + src if src.startswith('/') else src
        group['image'] = image_url
        page['primaryImageOfPage'] = {
            '@type': 'ImageObject', 'contentUrl': image_url, 'caption': hero_photo['caption'],
        }
    schema = {'@context': 'https://schema.org',
              '@graph': [page, group, breadcrumb_schema(api.BASE, api.TITLE, [('高校乐团', DIRECTORY), (name, route)])]}
    emit(api, route, name, profile['summary'], body, schema, hero_photo)


def build_showcase(api, contributions=None):
    entries = load_data()
    pilot=bool(json.loads(DATA.read_text(encoding='utf-8')).get('pilotOnly'))
    contributions=orchestra_contributions.publication_records(records=contributions)
    existing_slugs = [item['slug'] for item in entries]
    additions = {slug: record for slug,record in contributions.items()
                 if slug not in existing_slugs and record['profile']['state']=='ready'}
    listed_groups = {item['slug']: item['name'] for item in entries}
    listed_groups.update({slug: record['profile']['name'] for slug,record in additions.items()})
    for item in entries:
        record = contributions.get(item['slug'])
        if record:
            require(record['profile']['name']==item['name'] and record['profile']['university']==item['university'],'投稿简介与既有乐团身份不一致：'+item['slug'])
        item['_contribution'] = record
    archive_routes = []
    base = api.BASE
    status=f'共建试运行 · 当前收录 {len(listed_groups)} 支乐团。' if pilot else f'当前收录 {len(listed_groups)} 支乐团，面向全球高校持续征集。'
    directory_description='浏览高校民族乐团的演出照片、音乐会回看与资料出处。'+status
    directory_schema = {
        '@context': 'https://schema.org',
        '@graph': [
            {'@type': 'CollectionPage', '@id': base + DIRECTORY, 'url': base + DIRECTORY, 'name': '高校乐团｜国乐同台', 'description': directory_description, 'inLanguage': 'zh-CN', 'mainEntity': {'@type': 'ItemList', 'numberOfItems': len(listed_groups), 'itemListElement': [{'@type': 'ListItem', 'position': n, 'url': base + DIRECTORY + slug + '/', 'name': name} for n,(slug,name) in enumerate(listed_groups.items(),1)]}},
            breadcrumb_schema(base, api.TITLE, [('高校乐团', DIRECTORY)]),
        ],
    }
    emit(api, DIRECTORY, '高校乐团 · 乐团名录与演出档案', directory_description, directory_body(api.TITLE, entries, additions, pilot=pilot), directory_schema, entries[0]['cover'])
    for item in entries:
        route = DIRECTORY + item['slug'] + '/'
        group_id = base + route + '#orchestra'
        sources = item['sources']
        references = ([sources['article']] if sources.get('article') else []) + sources.get('references', [])
        citations = [{'@type': 'CreativeWork', 'url': reference['url'], 'name': reference['label']} for reference in references]
        citations += [{'@type': 'CreativeWork', 'url': doc['url'], 'name': doc['title']} for doc in item.get('documents', {}).values()]
        if sources.get('submission'):
            citations.append({'@type': 'CreativeWork', 'name': sources['submission']['label']})
        group = {'@type': 'MusicGroup', '@id': group_id, 'name': item['name'], 'alternateName': list(dict.fromkeys(name for name in [item.get('englishName'), item['shortName'], item.get('nickname')] if name)), 'url': base + route, 'description': item['summary'], 'genre': '中国民族音乐', 'memberOf': {'@type': 'CollegeOrUniversity', 'name': item['university']}, 'image': base + item['hero']['src']}
        if item.get('founded'):
            group['foundingDate'] = item['founded']
        if sources.get('officialBilibili'):
            group['sameAs'] = [sources['officialBilibili']['url']]
        schema = {
            '@context': 'https://schema.org',
            '@graph': [
                {'@type': 'WebPage', '@id': base + route, 'url': base + route, 'name': item['name'] + ' ' + item['shortName'] + '｜' + api.TITLE, 'description': item['summary'], 'inLanguage': 'zh-CN', 'about': {'@id': group_id}, 'primaryImageOfPage': {'@type': 'ImageObject', 'contentUrl': base + item['hero']['src'], 'caption': item['hero']['caption']}, 'citation': citations},
                group,
                breadcrumb_schema(base, api.TITLE, [('高校乐团', DIRECTORY), (item['name'], route)]),
            ],
        }
        founding = f'{item["foundedLabel"]}成立，' if item.get('founded') else ''
        description = f'认识{item["name"]}：{founding}了解乐团故事与校园活动，浏览 {len(item["gallery"])} 张真实活动照片和 {len(item["videos"])} 个演出回看入口。'
        if item.get('_archive'):
            archive = item['_archive']
            description = f'认识{item["name"]}：从2002年起的乐团故事，{len(archive["events"])}项有来源的活动、{len(archive["photos"])}幅照片与海报，以及音乐会曲目和视频回看。'
        emit(api, route, item['name'] + ' ' + item['shortName'] + ' · 乐团故事与音乐会回看', description, detail_body(api.TITLE, item), schema, item['hero'])
        if item.get('_archive'):
            archive_routes.extend(orchestra_archive.build_event_pages(api, item, item['_archive'], emit))
    for slug, record in additions.items():
        emit_contribution_detail(api, slug, record)
    target = api.REPO / 'scores/orchestras/intake-template.txt'
    target.write_text(INTAKE_TEMPLATE, encoding='utf-8')
    orchestra_contributions.build(api,contributions,known_slugs=existing_slugs)
    return [DIRECTORY, *(DIRECTORY + slug + '/' for slug in listed_groups), *archive_routes]
