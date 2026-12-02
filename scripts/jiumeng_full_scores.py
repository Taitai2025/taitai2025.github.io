"""Build the verified, password-protected Jiumeng full-score PDF catalogue.

The public input contains release URLs and musical metadata only. Downloading,
checking, and encrypting the PDFs happen before an entry reaches this module.
"""
from collections import Counter
from html import escape
import hashlib
import json
from pathlib import Path
import re
from urllib.parse import urlencode, urlparse

ROUTE = '/scores/library/jiumeng/'
TITLE = '久梦总谱'
DESCRIPTION = '按曲名、作曲家、编制、合集与画质查找久梦曲谱同步总谱 PDF，保留原合集顺序、页数及谱面说明。'
DATA_PATH = 'library/jiumeng/catalog.json'
GROUP = '久梦总谱 PDF'
PREVIEW_ORIGIN = 'https://guoyue-pdf-preview.yangshutai51.chatgpt.site'


def text(value):
    if value is None:
        return ''
    if not isinstance(value, (str, int, float)) or isinstance(value, bool):
        raise ValueError('Public catalogue text must be a string or number')
    return str(value).strip()


def public_url(value, *, source=False):
    value = text(value)
    parsed = urlparse(value)
    if not source and value.startswith('/scores/') and '..' not in parsed.path.split('/'):
        if not parsed.query and not parsed.fragment and parsed.path.lower().endswith('.pdf'):
            return value
    if parsed.scheme != 'https' or parsed.username or parsed.password or parsed.port or parsed.query or parsed.fragment:
        raise ValueError('Catalogue links must be permanent HTTPS URLs without credentials or query strings')
    if source:
        if parsed.hostname in ('www.bilibili.com', 'bilibili.com') and re.fullmatch(r'/video/BV[A-Za-z0-9]{10}/?', parsed.path):
            return value
    elif parsed.hostname == 'github.com' and re.fullmatch(r'/Taitai2025/taitai2025\.github\.io/releases/download/[^/]+/[^/]+\.pdf', parsed.path, re.I):
        return value
    raise ValueError('Catalogue links must point to the original video or this repository\'s published PDF')


def validate(data):
    if not isinstance(data, dict) or data.get('passwordProtected') is not True:
        raise ValueError('The full-score catalogue requires verified password-protected PDFs')
    updated = text(data.get('updatedAt'))
    if not re.fullmatch(r'\d{4}-\d{2}-\d{2}', updated):
        raise ValueError('updatedAt must be a verified YYYY-MM-DD publication date')
    collections, collection_ids = [], set()
    for item in data.get('collections', []):
        ident, title = text(item.get('id')), text(item.get('title'))
        if not re.fullmatch(r'[a-z0-9][a-z0-9_-]*', ident) or not title or ident in collection_ids:
            raise ValueError('Collections require unique ASCII IDs and a title')
        collection_ids.add(ident)
        collections.append({'id': ident, 'title': title})
    names = {item['id']: item['title'] for item in collections}
    items, identifiers, pdf_urls = [], set(), set()
    for order, item in enumerate(data.get('items', [])):
        ident, title = text(item.get('id')), text(item.get('title'))
        if not re.fullmatch(r'[A-Za-z0-9][A-Za-z0-9_-]*', ident) or not title or ident in identifiers:
            raise ValueError('PDF records require unique stable ASCII IDs and a title')
        identifiers.add(ident)
        pages = item.get('pages')
        size = item.get('bytes', 0)
        if not isinstance(pages, int) or isinstance(pages, bool) or pages <= 0:
            raise ValueError(f'PDF page count is missing or invalid: {ident}')
        if not isinstance(size, int) or isinstance(size, bool) or size < 0:
            raise ValueError(f'PDF byte count is invalid: {ident}')
        pdf = public_url(item.get('pdfUrl'))
        if pdf in pdf_urls:
            raise ValueError(f'Duplicate PDF URL must be merged before publication: {ident}')
        pdf_urls.add(pdf)
        source = public_url(item.get('sourceUrl'), source=True)
        bv = re.search(r'/video/(BV[A-Za-z0-9]{10})', source).group(1)
        if ident != bv:
            raise ValueError(f'PDF ID must match its original source video: {ident}')
        groups, group_ids = [], set()
        for group in item.get('collections', []):
            group_id = text(group.get('id'))
            if group_id not in collection_ids or group_id in group_ids:
                raise ValueError(f'Unknown or duplicate collection for {ident}')
            group_ids.add(group_id)
            sequence = text(group.get('sequence'))
            groups.append({'id': group_id, 'title': names[group_id], 'sequence': sequence})
        if not groups:
            raise ValueError(f'Every published PDF must belong to a collection: {ident}')
        aliases = item.get('aliases') or []
        if not isinstance(aliases, list):
            raise ValueError(f'aliases must be an array: {ident}')
        limitations, annotations = item.get('sourceLimitations') or [], item.get('sourceAnnotations') or []
        if not isinstance(limitations, list) or not isinstance(annotations, list):
            raise ValueError(f'Source limitations and annotations must be arrays: {ident}')
        sha = text(item.get('sha256'))
        if sha and not re.fullmatch(r'[a-f0-9]{64}', sha):
            raise ValueError(f'Invalid SHA-256: {ident}')
        row = {key: text(item.get(key)) for key in ('composer', 'ensemble', 'resolution', 'note', 'sourceTitle', 'contentNote', 'imageDimensions')}
        row['ensemble'] = row['ensemble'] or '编制见原谱'
        row['resolution'] = row['resolution'] or '原画质'
        row['sourceLimitations'] = list(dict.fromkeys(text(v) for v in limitations if text(v)))
        row['sourceAnnotations'] = list(dict.fromkeys(text(v) for v in annotations if text(v)))
        row.update(id=ident, title=title, pages=pages, bytes=size, pdfUrl=pdf,
                   sourceUrl=source, bv=bv, collections=groups, aliases=[text(v) for v in aliases], sha256=sha, order=order)
        items.append(row)
    return {'updatedAt': updated, 'passwordProtected': True, 'collections': collections, 'items': items}


def read(site):
    return validate(json.loads((site.SCORES / DATA_PATH).read_text(encoding='utf-8-sig')))


def validate_preview_origin(value):
    """Only the dedicated public reader may receive preview requests."""
    value = text(value)
    if value not in (PREVIEW_ORIGIN, PREVIEW_ORIGIN + '/'):
        raise ValueError('PDF previews must use the dedicated public preview service origin')
    return PREVIEW_ORIGIN


def read_preview_origin(site):
    config = json.loads((site.SCORES / 'library/jiumeng/preview.json').read_text(encoding='utf-8-sig'))
    return validate_preview_origin(config.get('origin'))


def link(url, label, css='', **attrs):
    extra = ''.join(f' {key.replace("_", "-")}="{escape(str(value), quote=True)}"' for key, value in attrs.items())
    cls = f' class="{escape(css, quote=True)}"' if css else ''
    return f'<a{cls} href="{escape(url, quote=True)}"{extra}>{escape(label)}</a>'


def sequence_number(value):
    match = re.search(r'\d+(?:\.\d+)?', value)
    return float(match.group()) if match else 1000000


def resolution_group(value):
    for label, pattern in [('4K', r'4\s*K'), ('1440P', r'1440\s*P'), ('1080P', r'1080\s*P'), ('720P', r'720\s*P')]:
        if re.search(pattern, value, re.I):
            return label
    return '其他画质'


def score_html(item, preview_origin=''):
    groups = item['collections']
    search = ' '.join([item['title'], item['composer'], item['ensemble'], item['bv'], item['sourceTitle'], item['note'], *item['aliases'], *item['sourceLimitations'], *item['sourceAnnotations'], *(g['title'] for g in groups)])
    scope = 'limited' if item['sourceLimitations'] else 'annotated' if item['note'] or item['sourceAnnotations'] else ''
    attrs = {
        'data-score-id': item['id'], 'data-title': item['title'], 'data-search': search,
        'data-ensemble': item['ensemble'], 'data-resolution': resolution_group(item['resolution']),
        'data-pages': str(item['pages']), 'data-scope': scope,
        'data-order': str(item['order']), 'data-collections': json.dumps([g['id'] for g in groups], ensure_ascii=False),
        'data-sequences': json.dumps({g['id']: sequence_number(g['sequence']) for g in groups}, ensure_ascii=False),
    }
    attributes = ' '.join(f'{key}="{escape(value, quote=True)}"' for key, value in attrs.items())
    group_labels = ''.join(f'<span>{escape(g["title"])}{(" · 第 " + escape(g["sequence"]) + " 项") if g["sequence"] else ""}</span>' for g in groups)
    composer = f'<span>{escape(item["composer"])}</span>' if item['composer'] else ''
    ordinary_notes = list(dict.fromkeys(v for v in [item['note'], *item['sourceAnnotations']] if v))
    note = f'<p class="jfs-note"><span>版本说明</span>{escape("；".join(ordinary_notes))}</p>' if ordinary_notes else ''
    limitation = f'<p class="jfs-limit"><span>原片限制</span>{escape("；".join(item["sourceLimitations"]))}</p>' if item['sourceLimitations'] else ''
    size = f'<span>{item["bytes"]/1048576:.1f} MB</span>' if item['bytes'] else ''
    sha = f'<dt>SHA-256</dt><dd class="jfs-digest">{item["sha256"]}</dd>' if item['sha256'] else ''
    source_title = f'<dt>原视频题名</dt><dd>{escape(item["sourceTitle"])}</dd>' if item['sourceTitle'] else ''
    content = f'<dt>收录内容</dt><dd>{escape(item["contentNote"])}</dd>' if item['contentNote'] else ''
    dimensions = f'<dt>谱页图像</dt><dd>{escape(item["imageDimensions"])}</dd>' if item['imageDimensions'] else ''
    info = f'<details class="jfs-file-info"><summary>文件信息</summary><dl>{source_title}<dt>来源视频</dt><dd>{item["bv"]}</dd><dt>原片画质</dt><dd>{escape(item["resolution"])}</dd>{dimensions}<dt>谱件形式</dt><dd>曲谱同步截图 PDF</dd>{content}{sha}</dl></details>'
    preview = link(preview_origin + '/pdf/' + item['id'], '预览 PDF', 'jfs-preview',
                   data_jfs_preview='', data_pdf_bytes=item['bytes'], target='_blank', rel='noopener',
                   aria_label='预览《'+item['title']+'》PDF') if preview_origin else ''
    actions_class = 'jfs-score-actions jfs-with-preview' if preview else 'jfs-score-actions'
    return f'''<li class="jfs-score" id="score-{item['id']}" {attributes}>
<div class="jfs-score-main"><h3>{escape(item['title'])}</h3><p class="jfs-byline">{composer}<span>{escape(item['ensemble'])}</span></p><p class="jfs-memberships">{group_labels}</p>{limitation}{note}{info}</div>
<div class="jfs-score-format"><strong>{item['pages']:,}<span> 页</span></strong><span class="jfs-quality">{escape(resolution_group(item['resolution']))}</span>{size}</div>
<div class="{actions_class}">{preview}{link(item['pdfUrl'], '下载 PDF', 'jfs-download', aria_label='下载《'+item['title']+'》PDF')}{link(item['sourceUrl'], '原视频', 'jfs-source', aria_label='查看《'+item['title']+'》原视频')}</div>
</li>'''


def options(values):
    return ''.join(f'<option value="{escape(value, quote=True)}">{escape(value)}</option>' for value in values)


def preview_template():
    return '''<template data-jfs-pdf-preview>
<dialog class="part-pdf-dialog jfs-preview-dialog" aria-labelledby="jfs-pdf-title" aria-describedby="jfs-pdf-status">
<div class="dialog-heading"><div><h2 id="jfs-pdf-title">总谱 PDF 预览</h2><p class="jfs-preview-meta" data-jfs-preview-meta></p></div><form method="dialog"><button class="button" autofocus>关闭</button></form></div>
<p id="jfs-pdf-status" class="meta" role="status" aria-live="polite">正在连接预览…</p>
<div class="actions jfs-preview-toolbar"><a class="button" data-jfs-pdf-download>下载 PDF</a><a class="button" data-jfs-pdf-new-tab target="_blank" rel="noopener">在新标签页打开</a><a href="/scores/contact/">获取查阅方式</a></div>
<div class="jfs-preview-placeholder" data-jfs-preview-placeholder>预览将在这里打开。</div>
<iframe title="总谱 PDF 预览" referrerpolicy="no-referrer" hidden></iframe>
</dialog>
</template>'''


def render(data, preview_origin=None):
    data = validate(data)
    preview_origin = validate_preview_origin(preview_origin) if preview_origin else ''
    preview_config = f' data-jfs-preview-origin="{escape(preview_origin, quote=True)}"' if preview_origin else ''
    items, collections = data['items'], data['collections']
    total = len(items)
    pages = sum(item['pages'] for item in items)
    counts = Counter(g['id'] for item in items for g in item['collections'])
    active_collections = [g for g in collections if counts[g['id']]]
    collection_links = ''.join(f'<a href="?{urlencode({"collection": g["id"]})}#catalog" data-collection="{g["id"]}"><span>{escape(g["title"])}</span><span class="jfs-count">{counts[g["id"]]}</span></a>' for g in active_collections)
    collection_options = ''.join(f'<option value="{g["id"]}">{escape(g["title"])}（{counts[g["id"]]}）</option>' for g in active_collections)
    ensembles = sorted({item['ensemble'] for item in items})
    resolutions = sorted({resolution_group(item['resolution']) for item in items}, key=lambda s: (s != '4K', s))
    return f'''<section class="jfs-masthead"><div class="shell">
<nav class="jfs-breadcrumb" aria-label="当前位置"><a href="/scores/library/">国乐谱汇</a><span aria-hidden="true">/</span><span>久梦总谱</span></nav>
<div class="jfs-title-row"><div><p class="eyebrow">曲谱同步 · 总谱 PDF</p><h1>久梦总谱</h1><p class="jfs-lead">从作品出发，找到你要读的那一版。</p></div><dl class="jfs-stats"><div><dt>总谱 PDF</dt><dd>{total:,}<span> 份</span></dd></div><div><dt>PDF 总页数</dt><dd>{pages:,}<span> 页</span></dd></div><div><dt>合集与专题</dt><dd>{len(active_collections)}<span> 类</span></dd></div></dl></div>
<p class="jfs-intro">久梦 quq 曲谱同步视频的谱面归档。保留合集顺序、来源与画质信息，便于选曲、听谱和配器学习。</p>
</div></section>
<div class="shell jfs-access"><div><strong>PDF 需打开密码</strong><span>目录可直接检索。查阅谱面请联系维护者，说明曲目与用途。</span></div><a href="/scores/contact/">获取查阅方式</a></div>
<div class="shell jfs-layout" id="catalog"{preview_config}>
<aside class="jfs-sidebar"><div class="jfs-sidebar-inner"><h2>按合集查找</h2><nav aria-label="总谱合集"><a href="?#catalog" data-collection="" aria-current="true"><span>全部总谱</span><span class="jfs-count">{total}</span></a>{collection_links}</nav><p class="jfs-side-note">同一视频只收录一份 PDF；交叉收录的合集共用同一文件。</p><a class="jfs-video-directory" href="/scores/sources/jiumeng-quq/">浏览曲谱同步视频目录</a></div></aside>
<section class="jfs-catalog" aria-labelledby="jfs-heading"><div class="jfs-catalog-title"><h2 id="jfs-heading" tabindex="-1">全部总谱</h2><span>更新于 <time datetime="{data['updatedAt']}">{data['updatedAt']}</time></span></div>
<form class="jfs-filters" data-jfs-filters hidden role="search" aria-label="检索久梦总谱">
<label class="jfs-search-label" for="jfs-query">搜索总谱</label><div class="jfs-search"><svg width="21" height="21" viewBox="0 0 24 24" fill="none" aria-hidden="true"><circle cx="10.5" cy="10.5" r="6.5" stroke="currentColor" stroke-width="1.7"/><path d="m16 16 5 5" stroke="currentColor" stroke-width="1.7" stroke-linecap="round"/></svg><input id="jfs-query" type="search" name="q" maxlength="180" autocomplete="off" placeholder="曲名、作曲家、乐器或 BV 号" aria-controls="jfs-results"></div>
<div class="jfs-filter-fields"><label class="jfs-mobile-collection">合集<select name="collection"><option value="">全部总谱</option>{collection_options}</select></label><label>编制<select name="ensemble"><option value="">全部编制</option>{options(ensembles)}</select></label><label>画质<select name="resolution"><option value="">全部画质</option>{options(resolutions)}</select></label><label>谱面范围<select name="scope"><option value="">全部谱面</option><option value="limited">有原片限制说明</option><option value="annotated">其他版本说明</option></select></label><label>排序<select name="sort"><option value="source">合集原顺序</option><option value="title">曲名顺序</option><option value="pages">页数从少到多</option></select></label></div>
<div class="jfs-filter-bottom"><span>保留所选合集的原始编号</span><button type="reset">清除筛选</button></div></form>
<noscript><p class="jfs-noscript">下方是完整目录。可使用浏览器“查找”搜索曲名，或启用 JavaScript 使用合集筛选与分页。</p></noscript>
<div class="jfs-results-bar"><p id="jfs-status" role="status" aria-live="polite" aria-atomic="true">共 {total:,} 份 PDF · {pages:,} 页</p><span>保留原版谱面</span></div>
<ul class="jfs-results" id="jfs-results">{''.join(score_html(item, preview_origin) for item in items)}</ul>
<div class="jfs-empty" id="jfs-empty" hidden><h3>没有找到匹配的总谱</h3><p>试试只输入曲名的一部分，或减少合集、编制和画质条件。</p><button type="button" data-jfs-clear>清除筛选</button></div>
<nav class="jfs-pagination" id="jfs-pagination" aria-label="总谱目录分页" hidden><button type="button" data-jfs-prev>上一页</button><span id="jfs-page-status"></span><button type="button" data-jfs-next>下一页</button></nav>
<div class="jfs-endnote"><p>页数为 PDF 实际页数。画质按原视频素材记录；封面、介绍及原片中的谱面说明随对应文件保留。节选、缺失声部等情况见条目说明。</p><p>谱面与原视频对应，具体版次请结合来源查阅。使用范围沿用查阅约定。发现版本问题可<a href="/scores/contact/">联系维护者</a>。</p></div>
</section></div>{preview_template() if preview_origin else ''}'''


def asset_url(site, name):
    digest = hashlib.sha256((site.SCORES / 'library/jiumeng' / name).read_bytes()).hexdigest()[:12]
    return ROUTE + name + '?v=' + digest


def build(site):
    data = read(site)
    site.output(ROUTE, TITLE, DESCRIPTION, render(data, read_preview_origin(site)), active='/scores/library/',
                script=asset_url(site, 'catalog.js'), extra_script=asset_url(site, 'preview.js'),
                styles=(asset_url(site, 'catalog.css'),))


def directory_link(site):
    data = read(site)
    count = len(data['items'])
    return '<div class="hero-actions">' + site.anchor(ROUTE, f'久梦总谱 · {count:,} 份 PDF', 'button primary') + '</div>'


def search_cards(site):
    """Use with the existing site-wide search; each result opens its exact record."""
    data = read(site)
    for item in data['items']:
        terms = ' '.join([item['title'], item['composer'], item['ensemble'], item['bv'], item['sourceTitle'], *item['aliases'], *(g['title'] for g in item['collections'])])
        route = ROUTE + '?' + urlencode({'q': item['bv']}) + '#score-' + item['id']
        attrs = site.filter_attr(terms, GROUP, item['ensemble'], title=item['title'], formats=('总谱', '曲谱同步', 'PDF'))
        meta = ' · '.join(v for v in (item['composer'], f'{item["pages"]} 页', item['resolution']) if v)
        yield site.card(item['title'], item['note'] or '曲谱同步谱面归档；PDF 需打开密码。', route,
                        badges=(GROUP, item['ensemble']), meta=meta, attrs=attrs)
