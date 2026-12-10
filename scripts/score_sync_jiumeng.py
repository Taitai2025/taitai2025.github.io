"""Build the original-link-only Jiumeng score-following catalogue.

Use build(site) from build-score-site.py to reuse the current shared shell.
This module never fetches, downloads or republishes video or score media.
"""
from collections import Counter
from html import escape
import json
from pathlib import Path
import re
import unicodedata
from urllib.parse import urlparse

ROUTE = '/scores/sources/jiumeng-quq/'
TITLE = '久梦quq · 曲谱同步目录'
DESCRIPTION = '按曲名、作曲者、编制与合集查找久梦quq的曲谱同步视频，核对原站谱面版本与公开信息。'
DATA_PATH = 'sources/jiumeng-quq/catalog.json'
PRIORITY_WORKS = ('湘西风情', '梦寻长安', '西北组曲', '射雕英雄传', '飞天', '春华秋实', '大潮', '印象国乐', '西部歌曲联奏', '天山盛会', '北京一夜', '草原英雄小姐妹', '秦兵马俑', '太阳颂', '四季组曲', '茉莉花', '永恒的东风', '五声组曲', '楚颂', '阿曼尼莎', '独克宗', '丝绸之路', '滇西土风三首', '阿瓦山', '滥竽充数', '狂想曲', '拉萨行', '卧虎藏龙', '丰年祭', '干将莫邪', '七彩之和', '红楼梦', '红楼梦组曲', '草原狂想', '赶街', '花好月圆', '国风', '若雪临枝', '好汉歌', '云南印象', '古槐寻根', '梅边四梦', '如是', '酒歌', '黄梅调', '我的祖国')
BV_PATTERN = re.compile(r'BV[A-Za-z0-9]{10}\Z')
DEFAULT_LICENSE = '未见可再分发谱件授权'


def text(value):
    if value is None:
        return ''
    if isinstance(value, (str, int, float)) and not isinstance(value, bool):
        return str(value).strip()
    raise ValueError('Catalogue text values must be strings or numbers')


def plain_list(value):
    if not value:
        return []
    if isinstance(value, str):
        return [value]
    if not isinstance(value, list):
        raise ValueError('Expected a list')
    return [text(item) for item in value if item is not None and text(item)]


def original_url(value, *, video_id=None):
    value = text(value)
    parsed = urlparse(value)
    if parsed.scheme != 'https' or parsed.username or parsed.password or parsed.port:
        raise ValueError(f'Invalid original source URL: {value}')
    if parsed.hostname not in ('www.bilibili.com', 'space.bilibili.com', 'bilibili.com'):
        raise ValueError(f'Only original Bilibili URLs are accepted: {value}')
    if video_id and parsed.path.rstrip('/') != '/video/' + video_id:
        raise ValueError(f'Video ID and source URL do not match: {video_id}')
    return value


def norm(value):
    return re.sub(r'[\s《》〈〉「」『』【】〖〗()（）:：·—\-，,。.!！?？]+', '', unicodedata.normalize('NFKC', value)).casefold()


def priority_for(work, explicit=False):
    # Match a work identity, not arbitrary text in a recording's long title.
    key = norm(work)
    return bool(explicit or (key and key in {norm(w) for w in PRIORITY_WORKS}))


def validate(data):
    if not isinstance(data, dict):
        raise ValueError('Catalogue must be an object')
    name = text(data.get('name')) or '久梦quq'
    profile = original_url(data.get('profile') or 'https://space.bilibili.com/520186738/')
    checked = text(data.get('checkedAt'))
    if checked and not re.fullmatch(r'\d{4}-\d{2}-\d{2}', checked):
        raise ValueError('checkedAt must use YYYY-MM-DD')
    collections, known_ids = [], set()
    for item in data.get('collections') or []:
        if not isinstance(item, dict):
            raise ValueError('Collection must be an object')
        title = text(item.get('title'))
        ident = text(item.get('id')) or title
        if not title or ident in known_ids:
            raise ValueError('Collections need unique IDs and nonempty titles')
        known_ids.add(ident)
        count = item.get('count')
        if count is not None and (not isinstance(count, int) or isinstance(count, bool) or count < 0):
            raise ValueError('Collection counts must be nonnegative integers')
        collections.append({'id': ident, 'title': title, 'url': original_url(item['url']) if item.get('url') else '', 'count': count})
    collection_names = {item['id']: item['title'] for item in collections}
    videos, ids = [], set()
    for item in data.get('videos') or []:
        if not isinstance(item, dict):
            raise ValueError('Video must be an object')
        ident = text(item.get('id'))
        title = text(item.get('title'))
        if not BV_PATTERN.fullmatch(ident) or not title:
            raise ValueError(f'Video needs a valid BV ID and nonempty title: {ident}')
        if ident in ids:
            raise ValueError(f'Duplicate BV ID: {ident}; merge source evidence explicitly')
        ids.add(ident)
        work = text(item.get('work'))
        group_ids = plain_list(item.get('collections'))
        group_names = list(dict.fromkeys(collection_names.get(g, g) for g in group_ids))
        row = {key: text(item.get(key)) for key in ('kind', 'composer', 'ensemble', 'duration', 'posted', 'versionNote', 'license', 'verification', 'sourceType', 'checkedAt')}
        row.update(id=ident, title=title, url=original_url(item.get('url') or f'https://www.bilibili.com/video/{ident}/', video_id=ident), work=work, kind=row['kind'] or '未分类', collections=group_names, priority=priority_for(work, item.get('priority') is True), order=len(videos), aliases=plain_list(item.get('aliases')))
        # Any explicit file claim needs its own evidence. This directory links videos only.
        if item.get('scoreFileAvailable') is True:
            raise ValueError(f'Score file availability must be handled by the separately verified source catalogue: {ident}')
        row['license'] = row['license'] or DEFAULT_LICENSE
        videos.append(row)
    videos.sort(key=lambda r: (not r['priority'], r['order']))
    return {'name': name, 'profile': profile, 'checkedAt': checked, 'videos': videos, 'collections': collections}


def link(url, label, css=''):
    cls = f' class="{escape(css, quote=True)}"' if css else ''
    return f'<a{cls} href="{escape(url, quote=True)}">{escape(label)}</a>'


def video_html(video):
    search = ' '.join([video['title'], video['work'], video['composer'], video['ensemble'], video['kind'], *video['collections'], *video['aliases'], video['id']])
    attrs = {'data-video-id': video['id'], 'data-search': search, 'data-kind': video['kind'], 'data-collections': json.dumps(video['collections'], ensure_ascii=False), 'data-priority': 'true' if video['priority'] else 'false', 'data-order': str(video['order']), 'data-posted': video['posted']}
    attributes = ' '.join(f'{key}="{escape(value, quote=True)}"' for key, value in attrs.items())
    meta = []
    if video['composer']:
        meta.append(escape(video['composer']))
    if video['ensemble'] and video['ensemble'] != video['kind']:
        meta.append(escape(video['ensemble']))
    if video['duration']:
        meta.append('时长 ' + escape(video['duration']))
    if video['posted']:
        date = escape(video['posted'])
        meta.append(f'<time datetime="{date}">{date}</time>' if re.fullmatch(r'\d{4}-\d{2}-\d{2}', video['posted']) else '原站日期 ' + date)
    groups = '<p class="jm-collections">合集 · ' + ' / '.join(escape(g) for g in video['collections']) + '</p>' if video['collections'] else ''
    note = '<p class="jm-version"><strong>版本说明</strong> ' + escape(video['versionNote']) + '</p>' if video['versionNote'] else ''
    special_license = '<p class="jm-license">许可信息 · ' + escape(video['license']) + '</p>' if video['license'] != DEFAULT_LICENSE else ''
    title = re.sub(r'^(?:〖曲谱同步〗|【曲谱同步】|\[曲谱同步\])\s*', '', video['title'])
    flag = '<span class="jm-priority">重点作品</span>' if video['priority'] else ''
    return f'''<li class="jm-video" {attributes}>
<div class="jm-row-kind"><span>{escape(video['kind'])}</span>{flag}</div>
<div class="jm-row-main"><h3>{link(video['url'], title)}</h3><p class="jm-meta">{' · '.join(meta) if meta else '更多版本与演出信息见原视频'}</p>{groups}{note}{special_license}</div>
<div class="jm-row-link">{link(video['url'], '原站看谱')}<span>{escape(video['id'])}</span></div>
</li>'''


def options(items):
    return ''.join(f'<option value="{escape(item, quote=True)}">{escape(item)}</option>' for item in items)


def render(data):
    data = validate(data)
    videos, collections = data['videos'], data['collections']
    kinds = sorted({v['kind'] for v in videos}, key=lambda x: (x == '未分类', x))
    groups = sorted({g for v in videos for g in v['collections']})
    total = len(videos)
    priority_count = sum(v['priority'] for v in videos)
    checked = f'<span>核对日期 <time datetime="{data["checkedAt"]}">{data["checkedAt"]}</time></span>' if data['checkedAt'] else ''
    entry_dates = [video['checkedAt'] for video in videos if re.fullmatch(r'\d{4}-\d{2}-\d{2}', video['checkedAt'])]
    if entry_dates:
        last = max(entry_dates)
        if last > data['checkedAt']:
            checked += f'<span>最近补录 <time datetime="{last}">{last}</time></span>'
    kind_counts = Counter(v['kind'] for v in videos)
    overview = ''.join(f'<span>{escape(kind)} <strong>{kind_counts[kind]}</strong></span>' for kind in kinds if kind != '未分类')
    group_filter = f'<label>合集<select name="collection"><option value="">全部合集</option>{options(groups)}</select></label>' if groups else ''
    collection_cards = []
    for item in collections:
        heading = link(item['url'], item['title']) if item['url'] else escape(item['title'])
        count = f'<span>原站标示 {item["count"]} 条</span>' if item['count'] is not None else ''
        collection_cards.append(f'<li><h3>{heading}</h3>{count}</li>')
    collection_html = f'<section class="shell jm-collection-section"><details><summary>按作者合集继续浏览 <span>{len(collections)} 个合集入口</span></summary><p class="jm-muted">合集入口打开原站视频，播放页可切换同合集作品。条数沿用原站标示。</p><ul class="jm-collection-grid">{"".join(collection_cards)}</ul></details></section>' if collection_cards else ''
    empty = '' if total else '<p class="jm-empty">目前没有可展示的视频条目，可先到作者原站浏览。</p>'
    return f'''<section class="jm-hero"><div class="shell">
<nav class="jm-breadcrumb" aria-label="当前位置"><a href="/scores/">国乐同台</a><span aria-hidden="true">/</span><a href="/scores/sources/">总谱资源导航</a><span aria-hidden="true">/</span><span>曲谱同步</span></nav>
<div class="jm-intro"><div><p class="eyebrow">BILIBILI · SCORE FOLLOWING</p><h1>{escape(data['name'])}<span>曲谱同步目录</span></h1><p class="jm-lead">一边听，一边读谱。把作品的结构、配器与演奏放在一起看。</p><p>按曲名、作曲者、编制或合集查找，进入作者原视频对照谱面。重点作品优先展示，同一作品的不同版本分别保留。</p><div class="hero-actions">{link('#catalog', '查找曲谱同步', 'button primary')}{link(data['profile'], '访问作者主页', 'button')}</div></div><aside class="jm-intro-note"><p>本页整理</p><strong>{total}<span> 条视频入口</span></strong><p>{priority_count} 条重点作品视频 · {len(kinds)} 种分类</p><div class="jm-small-note">每条记录对应一个原视频。作品版次与谱面说明见各自条目。</div></aside></div>
<div class="jm-source-meta">{checked}<span>作者 · {escape(data['name'])}</span><span>访问方式 · 原站视频查阅</span></div>
</div></section>
<section class="shell jm-rights" aria-label="资料口径"><p><strong>看谱与取谱</strong> 本目录链接原站曲谱同步视频。谱件获取、编配、分享和售卖范围，请查看具体版本的许可。</p><p>未单列许可说明的条目，尚未登记谱件再分发许可。</p><a href="/scores/sources/publication/">查看出版与许可证据</a></section>
{collection_html}
<section class="shell jm-catalog" id="catalog" aria-labelledby="catalog-title"><div class="jm-section-heading"><div><p class="eyebrow">从作品开始</p><h2 id="catalog-title">查找曲谱同步</h2></div><p class="jm-muted">只收录可追溯的原视频入口</p></div>
<form class="jm-filters" hidden data-jm-filters role="search" aria-label="筛选曲谱同步视频"><div class="jm-filter-fields"><label class="jm-query">曲名、作曲者、编制或合集<input type="search" name="q" maxlength="180" autocomplete="off" placeholder="七彩之和、彭修文、二胡" aria-controls="jm-results"></label><label>类别<select name="kind"><option value="">全部类别</option>{options(kinds)}</select></label>{group_filter}<label>排序<select name="sort"><option value="priority">重点作品优先</option><option value="source">整理顺序</option><option value="newest">按发布日期排序</option></select></label></div><div class="jm-filter-bottom"><label class="jm-checkbox"><input type="checkbox" name="priority">只看重点作品</label><button type="reset" class="jm-reset">清除筛选</button></div></form>
<noscript><p class="jm-noscript">以下完整目录可直接浏览。也可使用浏览器的页内查找寻找曲名或作曲者。</p></noscript>
<div class="jm-results-top"><p id="jm-status" role="status" aria-live="polite" aria-atomic="true">共 {total} 条视频入口</p><div class="jm-kind-counts">{overview}</div></div>
<ul class="jm-results" id="jm-results">{''.join(video_html(v) for v in videos)}</ul>{empty}<p class="jm-empty" id="jm-empty" hidden>没找到符合条件的视频。可以缩短搜索词，或清除筛选。</p>
<div class="jm-endnote"><p>视频页如有乐章、改编版或谱面与录音差异，本目录在对应条目保留说明。完整题名与最新说明请以原视频为准。</p><a href="/scores/contact/">补充条目或反馈版本信息</a></div></section>'''


def build(site):
    """Register output through the main builder, including its sitemap registry."""
    data = json.loads((site.SCORES / DATA_PATH).read_text(encoding='utf-8-sig'))
    site.output(ROUTE, TITLE, DESCRIPTION, render(data), active='/scores/sources/', script=ROUTE + 'catalog.js', styles=(ROUTE + 'catalog.css',))


