#!/usr/bin/env python3
from html import escape
from hashlib import sha256
import json
from pathlib import Path
import re
import sys
from urllib.parse import urlencode, urlparse
from xml.etree import ElementTree as ET

REPO = Path(__file__).resolve().parent.parent
SCORES = REPO / 'scores'
sys.path.insert(0, str(SCORES / 'tools'))
sys.dont_write_bytecode = True
from build_rosters import ALIASES, observed_label, window_json
import score_community
import campus_community
import score_publication
import score_sync_jiumeng
import jiumeng_full_scores
import licensed_arrangements
import search_han
from score_section_search import part_section_aliases

BASE = 'https://taitai2025.github.io'
TITLE = campus_community.BRAND
NAV = [
    ('/scores/', '首页'), ('/scores/events/', '民乐演出'),
    ('/scores/orchestras/', '高校乐团'), ('/scores/repertoire-index/', '演出曲目'),
    ('/scores/library/', '国乐谱汇'), ('/scores/community/', '交流共建'),
]
GENERATED_PAGES = set()
LIBRARY_SUITE_ORDER = (
    'taiyang-song', 'qicai-zhihe', 'hongloumeng-zuqu', 'siji-zuqu',
    'wusheng-zuqu', 'xibei-suite', 'caoyuan-yingxiong-xiaojiemei', 'ganjiang-moye',
)
LIBRARY_FOCUS_ORDER = (
    'qin-bingmayong', 'yinxiang-guoyue', 'wode-zuguo', 'chunhua-qiushi',
    'fengnian-ji', 'dachao', 'xibu-gequ-lianzou', 'chunjie-xuqu', 'yao-zu-wu-qu',
)
LIBRARY_SECTION_EXCLUSIONS = ('全曲', '整曲', '排练分段')


def sort_library_works(works):
    suite_rank = {slug: index for index, slug in enumerate(LIBRARY_SUITE_ORDER)}
    focus_rank = {slug: index for index, slug in enumerate(LIBRARY_FOCUS_ORDER)}

    def key(work):
        slug = work['slug']
        if slug in suite_rank:
            return (0, suite_rank[slug])
        movements = [label for label in work.get('movements', [])
                     if not label.lstrip().startswith(LIBRARY_SECTION_EXCLUSIONS)]
        if len(movements) >= 2:
            return (0, len(suite_rank))
        if slug in focus_rank:
            return (1, focus_rank[slug])
        return (2, 0)

    return sorted(works, key=key)

SEARCH_ALIASES = ('高笙', '中笙', '低笙', '高唢', '中唢', '次中音唢', '低唢', '低革胡', '筝', '贝司', '吊钹')
INSTRUMENT_GROUPS = {
    '笛子': ('梆笛', '曲笛', '新笛'),
    '竹笛': ('梆笛', '曲笛', '新笛'),
    '民族吹管': ('梆笛', '曲笛', '新笛', '箫', '埙', '高音笙', '中音笙', '低音笙', '高音唢呐', '中音唢呐', '次中音唢呐', '低音唢呐'),
    '弹拨乐': ('柳琴', '琵琶', '中阮', '大阮', '三弦', '古筝', '古琴', '扬琴'),
    '拉弦乐': ('高胡', '二胡', '中胡', '革胡', '低音革胡', '胡琴'),
}

def safe_url(value):
    if value.startswith('/scores/') and not value.startswith('//') and '..' not in value.split('/'):
        return value
    parsed = urlparse(value)
    if parsed.scheme == 'https' and parsed.netloc and not parsed.username and not parsed.password:
        return value
    raise ValueError(f'Unsupported link: {value}')

def anchor(url, label, classes=''):
    cls = f' class="{escape(classes)}"' if classes else ''
    return f'<a{cls} href="{escape(safe_url(url), quote=True)}">{escape(label)}</a>'

def badge(value, variant=''):
    return f'<span class="pill {variant}">{escape(value)}</span>'

def block(head, body):
    return f'<section class="shell"><div class="section-head"><h2>{escape(head)}</h2></div>{body}</section>'

def hero(eyebrow, title, copy, more='', sidebar=''):
    inner = f'<div><p class="eyebrow">{escape(eyebrow)}</p><h1>{escape(title)}</h1><p>{escape(copy)}</p>{more}</div>'
    cls = ' hero-layout' if sidebar else ''
    return f'<section class="hero"><div class="frame{cls}">{inner}{sidebar}</div></section>'

def sheet(name):
    digest = sha256((SCORES / name).read_bytes()).hexdigest()[:12]
    return f'<link rel="stylesheet" href="/scores/{name}?v={digest}">'

def shared_styles():
    return sheet('edition.css')

def head_links(active, lang='zh-CN'):
    toggle = ('<button class="menu-toggle" type="button" aria-expanded="false" '
              'aria-controls="site-navigation" hidden><span aria-hidden="true"></span>'
              '<span class="sr-only">'+('Menu' if lang=='en' else '导航菜单')+'</span></button>')
    if lang == 'en':
        return f'''<header class="site-header"><div class="frame"><a class="brand" href="/scores/en/"><span class="brand-seal" aria-hidden="true">同</span><span>{campus_community.ENGLISH_BRAND}</span></a>{toggle}<nav class="nav" id="site-navigation" aria-label="Main menu"><a href="/scores/en/" aria-current="page">Community</a><a href="#join">Contribute</a><details class="campus-nav-more"><summary>Browse in Chinese</summary><div class="campus-nav-menu"><a href="/scores/orchestras/" lang="zh-CN">乐团风采</a><a href="/scores/campus-events/" lang="zh-CN">各校演出</a><a href="/scores/library/" lang="zh-CN">国乐谱汇</a></div></details></nav><a class="header-action" href="/scores/" lang="zh-CN" hreflang="zh-CN">中文</a></div></header>'''
    def selected(path):
        return active == path or (path != '/scores/' and active.startswith(path))
    links = ''.join(f'<a href="{path}"{" aria-current=page" if selected(path) else ""}>{label}</a>' for path,label in NAV)
    legacy = [('/scores/tools/','排练工具'),('/scores/instruments/','乐器与分谱'),(jiumeng_full_scores.ROUTE,'久梦总谱'),('/scores/open/','免费谱库'),('/scores/sources/','官方总谱来源'),('/scores/arrangements/','编配案例'),('/scores/guides/','排练指南'),('/scores/campus-events/','各校演出'),('/scores/review/','音乐会审片室'),('/scores/updates/','版本动态'),('/scores/en/', 'English')]
    more = '<details class="campus-nav-more"><summary>更多</summary><div class="campus-nav-menu">'+''.join(f'<a href="{p}"{" aria-current=page" if selected(p) else ""}>{label}</a>' for p,label in legacy)+'</div></details>'
    brand = f'<a class="brand" href="/scores/"><span class="brand-seal" aria-hidden="true">同</span><span>{TITLE}</span></a>'
    search_path = '#home-q' if active == '/scores/' else '/scores/search/'
    planner = (f'<div class="header-end"><a class="site-lookup" href="{search_path}" aria-label="查找曲谱">'
               '<svg viewBox="0 0 24 24" aria-hidden="true" width="21" height="21"><circle cx="10.5" cy="10.5" r="7.25"/><path d="m16 16 5 5"/></svg></a>'
               '<a class="header-action" href="/scores/planner/"><svg aria-hidden="true" width="19" height="21" viewBox="0 0 20 22">'
               '<path d="M4 2h12v17l-6-4-6 4z"/></svg>我的选曲单</a></div>')
    return f'<header class="site-header"><div class="frame">{brand}{toggle}<nav class="nav" id="site-navigation" aria-label="主导航">{links}{more}</nav>{planner}</div></header>'

def footer_links(lang='zh-CN'):
    if lang == 'en':
        return f'''<footer class="site-footer"><div class="frame"><span>{campus_community.ENGLISH_BRAND}</span><nav class="actions" aria-label="Footer"><a href="/scores/" lang="zh-CN" hreflang="zh-CN">中文首页</a><a href="#join">Contribute</a><a href="{campus_community.DISCUSSIONS}">Discussions ↗</a></nav></div></footer>'''
    return f'<footer class="site-footer"><div class="frame"><span>{TITLE} · 全球高校民族乐团共建平台</span><nav class="actions" aria-label="页脚"><a href="/scores/community/share/">分享资源</a><a href="/scores/community/participate/">参与指南</a><a href="https://github.com/Taitai2025/taitai2025.github.io/discussions">社区讨论 ↗</a><a href="/scores/about/">使用说明</a><a href="/scores/contact/">联系与查阅</a><a href="/scores/updates/">版本动态</a><a href="/scores/support/">支持本站</a><a href="/#resume">个人主页</a><a href="/scores/en/" lang="en" hreflang="en">English</a></nav></div></footer>'

def output(route, title, desc, body, *, active='', script='', extra_script='', schema=None, index=True, styles=(), lang='zh-CN', social_image=None):
    assert route.startswith('/scores/') and route.endswith('/')
    if index:
        GENERATED_PAGES.add(route)
    canonical = BASE + route
    search_scripts = {'/scores/filters.js', '/scores/events/calendar.js', '/scores/campus-events/campus-events.js', '/scores/repertoire-index/repertoire.js', '/scores/community/forum.js', '/scores/sources/jiumeng-quq/catalog.js'}
    scripts = [path for path in (script, extra_script) if path]
    if any(urlparse(path).path in search_scripts for path in scripts):
        helper = '/scores/search-han.js'
        scripts.insert(0, helper)
        scripts = [
            urlparse(path).path + '?v=' + sha256((REPO / urlparse(path).path.lstrip('/')).read_bytes()).hexdigest()[:12]
            if urlparse(path).path in search_scripts or path == helper else path
            for path in scripts
        ]
    if route == '/scores/':
        scripts.append(campus_community.asset_url('cover.js'))
    js = ''.join(f'<script src="{path}" defer></script>' for path in scripts)
    robots = '' if index else '<meta name="robots" content="noindex, follow">'
    data = f'<script type="application/ld+json">{json.dumps(schema,ensure_ascii=False).replace("<",chr(92)+"u003c")}</script>' if schema else ''
    assert isinstance(styles, (tuple, list))
    assert all(urlparse(p).scheme == '' and urlparse(p).netloc == '' and p.startswith('/scores/') and '..' not in urlparse(p).path.split('/') and urlparse(p).path.endswith('.css') for p in styles)
    page_styles = ''.join(f'<link rel="stylesheet" href="{escape(p,quote=True)}">' for p in styles)
    site_name = campus_community.ENGLISH_BRAND if lang == 'en' else TITLE
    final_title = f'{title} | {site_name}' if lang == 'en' else f'{title}｜{site_name}'
    metadata = f'<meta property="og:type" content="website"><meta property="og:site_name" content="{site_name}"><meta property="og:title" content="{escape(final_title,quote=True)}"><meta property="og:description" content="{escape(desc,quote=True)}"><meta property="og:url" content="{canonical}">'
    if social_image:
        source, alt, width, height = social_image
        assert source.startswith(('/assets/', '/scores/orchestras/contributions/')) and '..' not in urlparse(source).path.split('/')
        props = {'image': BASE + source, 'image:alt': alt, 'image:width': width, 'image:height': height}
        metadata += ''.join(f'<meta property="og:{key}" content="{escape(str(value), quote=True)}">' for key, value in props.items())
        metadata += '<meta name="twitter:card" content="summary_large_image">'
    alternates = ''
    early_style = ''
    if route in ('/scores/', '/scores/en/'):
        # Keep the supplied photograph dimensions from widening the initial mobile layout.
        early_style = '<style>main img{max-width:100%;height:auto}</style>'
        for code, path in (('zh-CN', '/scores/'), ('en', '/scores/en/'), ('x-default', '/scores/')):
            alternates += f'<link rel="alternate" hreflang="{code}" href="{BASE}{path}">'
    skip_text = 'Skip to content' if lang == 'en' else '跳到正文'
    html = f"""<!doctype html>
<html lang="{lang}"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">{early_style}<title>{escape(final_title)}</title>
<meta name="description" content="{escape(desc,quote=True)}"><link rel="canonical" href="{canonical}">{alternates}{metadata}{robots}<link rel="icon" href="/scores/mark.svg" type="image/svg+xml"><link rel="stylesheet" href="/scores/style.css"><link rel="stylesheet" href="/scores/experience.css"><link rel="stylesheet" href="{score_community.asset_url('community.css')}"><link rel="stylesheet" href="{campus_community.asset_url('campus.css')}">{page_styles}{shared_styles()}{data}{js}<script src="/scores/experience.js" defer></script><script src="{campus_community.asset_url('campus-nav.js')}" defer></script></head>
<body><a class="skip" href="#main">{skip_text}</a>{head_links(active or route, lang)}<main id="main">{body}</main>
{footer_links(lang)}</body></html>
"""
    path = REPO / route.strip('/') / 'index.html'
    path.parent.mkdir(parents=True,exist_ok=True)
    path.write_text(html,encoding='utf-8',newline='\n')

def card(title, copy, url, *, badges=(), meta='', attrs='', extra=''):
    shown = ''.join(badge(x) for x in badges)
    stat = f'<p class="meta">{escape(meta)}</p>' if meta else ''
    return f'<article class="card"{attrs}><div class="tags">{shown}</div><h3>{anchor(url,title)}</h3><p>{escape(copy)}</p>{stat}{extra}</article>'

def grid(cards):
    return '<div class="cards">'+''.join(cards)+'</div>'

def fields_search(scope_choices, ensembles=(), scope_label='', extra_filters=()):
    def select(label,name,items):
        return f'<label>{escape(label)}<select name="{name}" data-filter-key="{name}"><option value="">全部</option>'+''.join(f'<option>{escape(x)}</option>' for x in sorted(set(items)))+'</select></label>'
    scopes = select(scope_label or ('获取方式' if not ensembles else '谱件类别'),'scope',scope_choices) if scope_choices else ''
    ensemble = select('编制','ensemble',ensembles) if ensembles else ''
    extras = ''.join(select(label,name,items) for name,label,items in extra_filters if items)
    return f'<form hidden class="tools" data-filters><div class="filters"><label>搜索<input type="search" maxlength="180" placeholder="曲名、作曲家、乐器或机构"></label>{scopes}{ensemble}{extras}</div><div class="filter-summary"><p class="filtered-count" data-filter-status role="status"></p><button type="reset" class="button">清除筛选</button></div></form>'

def filter_attr(search, scope='', ensemble='', *, title='', formats=(), facets=None):
    title_attr = f' data-work-title="{escape(title,quote=True)}"' if title else ''
    format_attr = f' data-formats="{escape("|".join(formats),quote=True)}"' if formats else ''
    facet_attrs = ''.join(f' data-{key}="{escape("|".join(values),quote=True)}"' for key,values in (facets or {}).items())
    return f' data-entry data-search="{escape(search,quote=True)}" data-scope="{escape(scope,quote=True)}" data-ensemble="{escape(ensemble,quote=True)}"{title_attr}{format_attr}{facet_attrs}'

def filtered(cards, groups, ensembles=(), scope_label='', extra_filters=()):
    return '<section class="shell">'+fields_search(groups,ensembles,scope_label,extra_filters)+grid(cards)+'<p hidden data-filter-empty class="callout">没有匹配条目。可减少筛选条件，或试试曲名简称、乐器名称。</p></section>'

def fact_list(pairs):
    return '<dl class="facts">'+''.join(f'<dt>{escape(k)}</dt><dd>{escape(v)}</dd>' for k,v in pairs if v)+'</dl>'

def get_details(w):
    return '/scores/work/'+w['slug']+'/'

def get_open(w):
    return '/scores/open/'+w['slug']+'/'

def full_score_label(w, *, conductor=False):
    if w.get('fullScoreNotation')=='staff':return '五线谱总谱'
    return '简谱指挥总谱' if conductor else '简谱总谱'

def file_section(w):
    cards=[]
    groups=[('combined','合订 PDF'),('parts','独立分谱'),('fullScores',full_score_label(w))]
    if w.get('complete'):groups.insert(0, ('complete','完整交付 ZIP'))
    if w.get('packages'):groups.append(('packages','完整交付包'))
    for key,label in groups:
        links=[]
        for item in w[key]:
            measure = (f'{item["count"]:,} 份独立分谱及合订本' if key == 'complete' else
                f'{item["pages"]:,} 页' if 'pages' in item else
                f'{item["count"]:,} 份 PDF' if 'count' in item else '完整文件与校订记录')
            size=f'{item["bytes"]/1048576:.1f} MiB'
            links.append(f'<li>{anchor(item["url"], item["label"])} <small>{measure} · {size}</small></li>')
        empty = {'combined': '这一版本未登记合订本。', 'parts': '这一版本未登记独立分谱包。', 'fullScores': '这一版本未登记独立指挥总谱。'}
        text = '<ul>'+''.join(links)+'</ul>' if links else f'<p class="muted">{empty[key]}</p>'
        cards.append(f'<article class="card"><h3>{label}</h3>{text}</article>')
    return grid(cards)

def work_card(w, filtering=True, group=''):
    search = ' '.join([w['title'],w['composer'],w['ensemble'],w['kind'],w['version'],*w['tags'],*w.get('movements',[])])
    formats = ['简谱', '分谱', '简谱分谱', *w['variants']]
    if w['combined']:
        formats.append('合订本')
    if w['fullScores']:
        formats.extend(('总谱','五线谱','五线谱总谱') if w.get('fullScoreNotation')=='staff'
            else ('总谱', '简谱总谱', '指挥总谱', '简谱指挥总谱'))
    attrs=filter_attr(search,group or w['kind'],w['ensemble'],title=w['title'],formats=formats,facets={'format': formats})
    badges = [w['ensemble'], w['kind'], '简谱分谱']
    if w['fullScores']:
        badges.append(full_score_label(w,conductor=True))
    return card(w['title'],w['summary'],get_details(w),badges=badges,
        meta=f'{w["partCount"]} 份独立分谱 · {w["version"]}', attrs=attrs if filtering else '')

def instrument_terms(names, search_aliases=None):
    extra = search_aliases or {}
    return list(dict.fromkeys([
        *names, *(alias for alias in SEARCH_ALIASES if ALIASES[alias] in names),
        *(alias for name in names for alias in extra.get(name, [])),
        *(group for group,members in INSTRUMENT_GROUPS.items() if any(name in members for name in names)),
    ]))

def melody_variants(parts, *, infer_pairs):
    names = {item['filename'] for item in parts}
    marker = re.compile(r'_带主旋律(?=[_｜.]|$)')
    inferred_without = set()
    if infer_pairs:
        for name in names:
            if len(marker.findall(name)) == 1 and '主旋律备用' not in name:
                candidate = marker.sub('', name)
                if candidate in names and '主旋律' not in candidate:
                    inferred_without.add(candidate)
    variants = {}
    for name in names:
        if re.search(r'(?:_|｜|^)主旋律备用(?=[_｜.]|$)', name):
            variants[name] = 'reserve'
        elif name.endswith('_无提示.pdf'):
            variants[name] = 'without'
        elif name.endswith('_带提示.pdf'):
            variants[name] = 'with'
        elif re.search(r'(?:_|｜|^)(?:不带|无)主旋律(?:提示)?(?=[_｜.]|$)', name) or name in inferred_without:
            variants[name] = 'without'
        elif re.search(r'(?:_|｜|^)带主旋律(?:／主奏提示|提示)?(?=[_｜.]|$)', name):
            variants[name] = 'with'
        else:
            variants[name] = 'unknown'
    return variants

def part_formats(melody):
    formats = [term for term in ('首调', '固定调', '五线谱') if any(term in name for name in melody)]
    states = set(melody.values())
    if 'with' in states:
        formats.append('带主旋律')
    if 'without' in states:
        formats.append('不带主旋律')
    if any('A3' in name for name in melody):
        formats.append('A3')
    return formats

def voice_section(w, variants, search_aliases=None):
    grouped={}
    scope_labels=w.get('partScopeLabels',{})
    section_aliases = part_section_aliases(w, variants)
    def scope_label(part):
        return scope_labels.get(part['filename'].split('_',1)[0], '')
    for item in variants:
        grouped.setdefault(observed_label(item['filename'], w['slug']), []).append(item)
    if not grouped:
        return ''
    lines=[]
    example=''
    for entry in w['roster']:
        label=entry['label']
        files=grouped.pop(label,[])
        if not files:
            continue
        if not example or label == '高音笙':
            example_format = next((name for name in ('首调', '固定调', '五线谱')
                                   if any(name in item['filename'] for item in files)), '')
            example = ' '.join(filter(None, (label, example_format)))
        lookup=' '.join([label,*instrument_terms(entry['instruments'], search_aliases)])
        optional=' · 可选' if entry['kind']=='optional' else ' · 备用' if entry['kind']=='reserve' else ' · 原合谱参考' if entry['kind']=='reference' else ''
        items=''.join(
            f'<li data-filename="{escape(p["filename"],quote=True)}" data-melody="{w["melody"][p["filename"]]}" '
            + (f'data-part-scope="{escape(scope_label(p),quote=True)}" ' if scope_label(p) else '')
            + (f'data-part-section="{escape(section_aliases[p["filename"]],quote=True)}" ' if p['filename'] in section_aliases else '')
            + f'data-part-pages="{p["pages"]}">{escape(p["filename"])} <small>· '
            + (f'{escape(scope_label(p))} · ' if scope_label(p) else '')
            + f'{p["pages"]} 页</small></li>'
            for p in files
        )
        lines.append(f'<details class="voice-list"{filter_attr(lookup)}><summary>{escape(label)} <small><span data-voice-count>{len(files)}</span> 份{optional}</small></summary><ul>{items}</ul></details>')
    assert not grouped, f'Rebuild scores/tools/rosters.json for {w["slug"]}'
    example = escape(example, quote=True)
    search=f'<form hidden class="tools" data-filters><label class="field">筛选文件<input type="search" maxlength="180" placeholder="如 {example}"></label><p class="filtered-count" data-filter-status role="status"></p></form>'
    availability = ('<div class="actions" data-part-link-state hidden>'
                    '<span class="meta" data-part-link-message role="status"></span>'
                    '<button class="button" type="button" data-part-link-retry hidden>重试分谱链接</button></div>')
    links=anchor('/scores/instruments/','全库乐器索引')+' · '+anchor(get_details(w)+'#files','下载本曲全集')
    release_tags=escape(' '.join(dict.fromkeys(urlparse(p['url']).path.split('/')[-2] for p in w['parts'])),quote=True)
    preview='''<template data-part-pdf-preview>
<dialog class="part-pdf-dialog" aria-labelledby="part-pdf-title" aria-describedby="part-pdf-status">
<div class="dialog-heading"><h2 id="part-pdf-title">分谱 PDF</h2><form method="dialog"><button class="button">关闭</button></form></div>
<p id="part-pdf-status" class="meta" role="status">正在读取 PDF…</p>
<div class="actions"><a class="button" data-part-pdf-download>下载此 PDF</a><a class="button" data-part-pdf-new-tab target="_blank" rel="noopener" hidden>在新标签页打开</a></div>
<iframe title="分谱 PDF 预览" hidden></iframe>
</dialog>
</template>'''
    return f'<section class="shell" id="voices" data-part-work="{escape(w["slug"],quote=True)}" data-part-tags="{release_tags}"><h2>分谱文件索引</h2><p class="meta">展开声部可核对文件名和实际页数。已发布单件链接的分谱可直接打开 PDF。兼奏、备用和不同谱式分别显示，PDF 使用该版本原有口令。</p>{search}{availability}<div class="voice-index">{"".join(lines)}</div><p hidden data-filter-empty class="callout">没有匹配文件。试试乐器原名、简谱版本或乐章。</p><p class="actions">{links}</p>{preview}</section>'

def instruments_page(works, families, search_aliases, licensed=()):
    library={}
    for work in works:
        canonicals={name for line in work['roster'] for name in line['instruments']}
        for name in canonicals:
            library.setdefault(name,[]).append({'title':work['title'],
                'url':get_details(work)+'?'+urlencode({'q':name})+'#voices'})
    for record in licensed:
        for name,url in record.get('instrumentLinks',{}).items():
            library.setdefault(name,[]).append({'title':record['title'],'url':url,'kind':record['kind']})
    cards=[]
    categories={}
    for family,names in families.items():
        for name in names:
            group=library.get(name)
            if not group or name in categories:
                continue
            categories[name]=family
            rows=[]
            for w in group:
                label=w['title']+(' · '+w['kind'] if w.get('kind') else '')
                rows.append('<li>'+anchor(w['url'],label)+'</li>')
            lookup=' '.join([*instrument_terms([name], search_aliases),family,*(w['title'] for w in group)])
            cards.append(f'<article class="card"{filter_attr(lookup,family)}><h3>{escape(name)}</h3><p class="meta">{escape(family)} · {len(group)} 个曲目版本</p><ul class="compact-list">{"".join(rows)}</ul></article>')
    assert set(categories)==set(library)
    desc='按曲笛、高音笙、唢呐、琵琶、二胡、中阮等乐器查找国乐谱汇的简谱分谱、谱式和 ZIP 内文件页数。'
    intro=hero('专业谱库','按乐器找简谱分谱','按乐器找到曲目，再核对具体乐章、固定调或首调、主旋律提示和页数。这里列出已发布文件中的乐器。')
    output('/scores/instruments/','按乐器找简谱分谱',desc,intro+filtered(cards,categories.values(),scope_label='乐器类别'),active='/scores/library/',script='/scores/filters.js')

def work_pages(works, parts, publication, search_aliases=None, repertoire=None):
    repertoire = repertoire or {}
    for w in works:
        route=get_details(w)
        score_label='简谱与五线谱分谱' if '五线谱' in w['variants'] else '简谱分谱'
        programme_link = anchor(route+"#campus-programmes", "查看高校节目单", "button") if w['slug'] in repertoire else ""
        h=hero(w['ensemble'],w['title']+score_label,w['summary'],f'<div class="hero-actions">{anchor(route+"#files","查看文件","button primary")}{anchor(route+"#voices","按声部找分谱","button")}{programme_link}</div>')
        variants=parts.get(w['slug'],[])
        versions=w['variants']
        sections=w.get('movements',[])
        has_rehearsal_sections=any(section.startswith('排练分段') for section in sections)
        section_label='乐章'
        if has_rehearsal_sections:
            has_movements=any(not section.startswith(LIBRARY_SECTION_EXCLUSIONS) for section in sections)
            section_label='乐章与排练分段' if has_movements else '全曲与排练分段'
        detail=f'<section class="shell"><div class="cards two"><article class="card"><h2>这套谱包含什么</h2>{fact_list([("曲目",w["title"]),("作曲与编曲",w["composer"] or "署名待补录"),("编制",w["ensemble"]),("现行版本",w["version"]),(section_label, "、".join(sections)),("分谱",str(w["partCount"])+" 份"),("谱面", "、".join(versions))])}<p class="meta">分谱按实际文件计数。同一声部可能有不同乐章、排练分段、谱式或提示版本。</p></article><article class="card"><h2>这一版怎样核对</h2>{fact_list([("文件核验",w["quality"]),("内容校勘",w.get("contentReview","这一版的校勘说明还在整理。")),("制谱权利",w["rights"]),("实际排练", w.get("rehearsal","本站还没有这一版的试奏记录。")),("修订说明",w["note"])])}<p class="meta">打算合排时，可以先查版本和实际试奏的记录。</p></article></div></section>'
        roster=voice_section(w, variants, search_aliases)
        package_note=('完整交付包与 PDF 使用相同的查阅口令。' if w.get('packages') else
            '完整交付 ZIP 可直接解压。' if w.get('complete') else '')
        files=f'<section class="shell" id="files"><h2>乐谱版本与下载</h2>{file_section(w)}<p class="meta">{package_note}解压分谱 ZIP 后，输入对应的口令即可打开单份 PDF。准备用于演出、公开分享或再次发行时，请查对应谱本的使用许可。</p></section>'
        feedback=f'<section class="shell"><div class="callout">有错音、错拍、换页或缺席声部问题时，可使用{anchor("/scores/tools/cooperation/","校谱反馈模板")}记录曲名、版次、小节和声部。</div></section>'
        assets='独立'+score_label+'与合订本'+('，另附'+full_score_label(w,conductor=True) if w['fullScores'] else '')
        desc=f'{w["title"]} {w["ensemble"]}。{w["partCount"]} 份{assets}。查看谱面、版次、声部搜索和发布范围。'
        schema={'@context':'https://schema.org','@type':'WebPage','name':w['title']+score_label,'url':BASE+route,'description':desc}
        evidence = score_publication.work_evidence(sys.modules[__name__], publication.get(w['slug'], []))
        output(route,w['title']+score_label+' '+w['ensemble'],desc,h+score_community.access_notice(w['title'],w['version'])+detail+evidence+files+roster+repertoire.get(w['slug'], "")+feedback,active='/scores/library/',script='/scores/filters.js',extra_script='/scores/part-pdf.js',schema=schema)

def open_metadata(w):
    music_format=w.get('format','五线谱总谱')
    formats=[music_format]
    formats.extend(term for term in ('五线谱', '简谱', '分谱', '总谱', '工尺谱', '减字谱', '缩谱') if term in music_format)
    if music_format.startswith('古琴减字谱'):
        formats.extend(('古琴谱', '古琴减字谱'))
    notations=[name for marker,name in [('五线谱','五线谱'),('简谱','简谱'),('工尺','工尺谱'),('减字谱','古琴减字谱')] if marker in music_format]
    return {'formats': list(dict.fromkeys(formats)), 'notations': notations, 'instruments': w.get('instruments',[])}

def open_card(w, group=''):
    music_format=w.get('format','五线谱总谱')
    meta=open_metadata(w)
    search=' '.join([w['title'],w['composer'],w.get('composerEn',''),w['edition'],w['provider'],w['rightsStatus'],w['license'],*meta['formats'],*instrument_terms(meta['instruments'])])
    return card(w['title'],w['edition'],get_open(w),badges=(w['rightsStatus'],music_format),
                meta=f'{w["pages"]} 页 · {w["provider"]}',attrs=filter_attr(search,group or w['rightsStatus'],title=w['title'],formats=meta['formats'],facets={'notation':meta['notations'],'instrument':meta['instruments']}))

def open_download_label(w):
    kind=w.get('downloadType','')
    path=urlparse(w['download']).path.lower()
    if kind=='zip' or path.endswith('.zip'):
        return '下载总分谱 ZIP'
    if kind=='pdf' or path.endswith('.pdf'):
        return '获取原站 PDF'
    return '获取原站文件'

def open_pages(opens):
    for w in opens:
        route=get_open(w)
        music_format=w.get('format','五线谱总谱')
        desc=f'{w["title"]}，{w["composer"]}。{w["edition"]}。查看{music_format}的出处、许可和原谱下载。'
        links=f'<div class="hero-actions">{anchor(w["source"],"查看原版来源","button primary")}'
        volumes=w.get('volumes',[])
        if volumes:
            links+=anchor(route+'#volumes','查看各卷下载','button')
        elif w['download'] != w['source']:
            links+=anchor(w['download'],open_download_label(w),'button')
        links+='</div>'
        d=hero('免费谱库 · 原谱',w['title'],w['details'],links)
        d+=score_publication.free_work_evidence(sys.modules[__name__],w)
        d+=f'<section class="shell"><div class="cards two"><article class="card"><h2>版本与编制</h2>{fact_list([("作曲",w["composer"] or "署名待补录"),("版本",w["edition"]),("谱种",music_format),("编制与乐器","、".join(w.get("instruments",[]))),("来源",w["provider"]),("收录范围",str(w["pages"])+" 页")])}</article><article class="card"><h2>许可依据</h2><p>{escape(w["license"])}</p><p class="meta">按此谱本的标注及适用地区核对后使用。衍生谱、演出录音与现代改编需另看对应条款。</p>'
        if w.get('licenseUrl'): d+=anchor(w['licenseUrl'],'查看公版或许可说明')
        d+='</article></div></section>'
        if volumes:
            rows=[]
            for volume in volumes:
                start,end=volume['scanPages']
                rows.append(f'<li>{anchor(volume["download"],volume["label"]+" · 原册 PDF")} <small>第 {start}–{end} 页</small></li>')
            d+=f'<section class="shell" id="volumes"><h2>各卷原谱</h2><p>按各册的 PDF 页序查找本曲。</p><ul>{"".join(rows)}</ul></section>'
        output(route,w['title']+' '+music_format,desc,d,active='/scores/open/')
    desc='筛选公版或开放许可的古典总谱与历史谱本，逐谱提供版次、原谱出处、下载与许可说明。'
    extra_filters=[('notation','记谱方式',[n for w in opens for n in open_metadata(w)['notations']]),('instrument','编制与乐器',[n for w in opens for n in w.get('instruments',[])])]
    output('/scores/open/','免费总谱和开放乐谱',desc,hero('开放曲谱和公版来源','免费谱库','用于选曲、研究与配器的原版谱本。先按记谱方式和乐器筛选，再核对版次、许可与原站下载。',licensed_arrangements.directory_link(sys.modules[__name__]))+filtered([open_card(w) for w in opens],[w['rightsStatus'] for w in opens],scope_label='许可',extra_filters=extra_filters),script='/scores/filters.js')

def source_card(w, group=''):
    provider=w.get('provider','')
    meta=' · '.join(str(x) for x in (w.get('composer'),provider,w.get('edition'),f'{w["pages"]} 页' if 'pages' in w else '') if x)
    desc=w.get('notes') or w.get('license') or '在原机构查看版本与使用条款。'
    title=w['title']
    category=w.get('category','')
    search=' '.join([title,w.get('composer',''),provider,desc,category,w.get('edition',''),w['access'],w.get('accessDetail','')])
    score_evidence=' '.join([title,category,w.get('details',''),desc])
    formats=[]
    if re.search(r'总[分谱]',score_evidence):
        formats.append('总谱')
    if re.search(r'分谱|总分谱',score_evidence):
        formats.append('分谱')
    version_links = ''
    if w.get('scoreVersions'):
        rows = ''.join(f'<li>{anchor(version["source"],version["label"]+" · PDF")}<small>文件 {version["pages"]} 页 · 总谱正文第 {escape(version["scorePages"])} 页</small></li>' for version in w['scoreVersions'])
        version_links = f'<details class="source-versions"><summary>展开 {len(w["scoreVersions"])} 个官方总谱版本</summary><ul class="source-version-list">{rows}</ul><p class="meta">原站核对：<time datetime="{escape(w["checkedAt"])}">{escape(w["checkedAt"])}</time>。分谱申请与使用条件请查看上方原机构页面。</p></details>'
    return card(title,desc,w['source'],badges=(w['access'],),meta=meta,extra=version_links,attrs=filter_attr(search,group or w['access'],title=title,formats=formats,facets={'provider':[provider or '综合资源']}))

def source_page(sources):
    intro=hero('官方谱源与出版入口','民族管弦乐总谱导航','从原机构下载、申请、租借或购买。按曲名、出版社、乐团及获取方式查找。',
               '<div class="hero-actions">'+anchor(score_publication.ROUTE,'查看出版及许可证据','button primary')+anchor(jiumeng_full_scores.ROUTE,'久梦总谱 · 内部参考','button')+anchor(score_sync_jiumeng.ROUTE,'曲谱同步视频目录','button')+'</div>')
    intro+='<section class="shell"><p class="callout">教育谱与活动限定谱，请查看谱本说明。编配、出版和再分发分别按相关授权处理。</p></section>'
    output('/scores/sources/','全球民族管弦乐总谱资源导航','收录香港中乐团、新加坡华乐团、台湾国乐团、吹鼓吹小站及出版商的官方谱源，覆盖下载、申请、购买与租借。',intro+filtered([source_card(w) for w in sources],[w['access'] for w in sources],extra_filters=[('provider','来源机构',[w.get('provider') or '综合资源' for w in sources])]),script='/scores/filters.js')

def search_page(works, opens, sources, edition_data):
    groups=('已发布简谱','开放谱本','官方及出版谱源',licensed_arrangements.ACCESS,'出版与版次记录',jiumeng_full_scores.GROUP)
    cards=[*(work_card(w,group=groups[0]) for w in works),*(open_card(w,group=groups[1]) for w in opens),
           *(source_card(w,group=groups[2]) for w in sources),licensed_arrangements.search_card(sys.modules[__name__]),
           licensed_arrangements.march_card(sys.modules[__name__]),
           licensed_arrangements.summer_card(sys.modules[__name__]),
           *score_publication.search_cards(sys.modules[__name__],edition_data,groups[4]),
           *jiumeng_full_scores.search_cards(sys.modules[__name__])]
    desc='同时查找曲名、乐器和出版谱源，再按资源类型筛选搜索结果。'
    intro=hero(TITLE,'搜索谱库',desc)
    output('/scores/search/','搜索谱库',desc,intro+filtered(cards,groups,scope_label='资源类型'),script='/scores/filters.js',index=False)

def write_sitemap():
    namespace='http://www.sitemaps.org/schemas/sitemap/0.9'
    ET.register_namespace('',namespace)
    root=ET.parse(REPO/'sitemap.xml').getroot()
    for row in list(root):
        loc=row.findtext(f'{{{namespace}}}loc','')
        if loc.startswith(BASE+'/scores/'): root.remove(row)
    # Include authored static guides and helpers with canonical URLs and no noindex marker.
    for folder in ('guides','tools','orchestras'):
        for file in sorted((SCORES/folder).rglob('index.html')):
            rel='/' + file.parent.relative_to(REPO).as_posix() + '/'
            expected=f'<link rel="canonical" href="{BASE}{rel}"'
            txt=file.read_text()
            if expected in txt and 'content="noindex' not in txt: GENERATED_PAGES.add(rel)
    score_root=ET.Element(f'{{{namespace}}}urlset')
    for sitemap,sitemap_path in ((root,REPO/'sitemap.xml'),(score_root,SCORES/'sitemap.xml')):
        for route in sorted(GENERATED_PAGES):
            url=ET.SubElement(sitemap,f'{{{namespace}}}url')
            ET.SubElement(url,f'{{{namespace}}}loc').text=BASE+route
        ET.indent(sitemap,space='  ')
        ET.ElementTree(sitemap).write(sitemap_path,encoding='utf-8',xml_declaration=True)
    robots=(REPO/'robots.txt').read_text()
    assert 'Disallow: /scores' not in robots
    assert all(f'Sitemap: {BASE}{route}' in robots.splitlines() for route in ('/sitemap.xml','/scores/sitemap.xml'))

def refresh_shared_shell():
    """Use one public navigation on authored helpers as well as generated pages."""
    css = f'<link rel="stylesheet" href="{campus_community.asset_url("campus.css")}">'
    script = f'<script src="{campus_community.asset_url("campus-nav.js")}" defer></script>'
    instrument = (f'<link rel="stylesheet" href="{campus_community.asset_url("soundscape.css")}">'
                  f'<script src="{campus_community.asset_url("soundscape.js")}" defer></script>')
    for path in sorted(SCORES.rglob('index.html')):
        if path.relative_to(SCORES).parts[0] in ('review', 'winter-review'):
            continue
        route = '/' + path.parent.relative_to(REPO).as_posix() + '/'
        text = path.read_text(encoding='utf-8')
        if f'<link rel="canonical" href="{BASE}{route}"' not in text or '<header class="site-header">' not in text:
            continue
        active = route
        lang = 'en' if route == '/scores/en/' else 'zh-CN'
        if route.startswith(('/scores/work/','/scores/edition/')):
            active = '/scores/library/'
        # Folio drawings are decorative and never replace programme material.
        if lang == 'zh-CN':
            section = route.removeprefix('/scores/').split('/')[0]
            picture = ('pipa' if section in ('library','instruments','search','edition','arrangements','contact') else
                       'zheng' if section in ('work','sources','planner','repertoire-index','updates') else 'dizi')
            title_match = re.search(r'<h1>([^<>]{1,6})</h1>', text)
            small = ' data-small-plate' if title_match else ''
            text = re.sub(r'<body(?: data-plate="(?:pipa|zheng|dizi)"(?: data-small-plate)?)?>',
                          f'<body data-plate="{picture}"{small}>', text, count=1)
        text = re.sub(r'<header class="site-header">.*?</header>', lambda match:head_links(active, lang), text, count=1, flags=re.S)
        text = re.sub(r'<footer class="site-footer">.*?</footer>', lambda match:footer_links(lang), text, count=1, flags=re.S)
        css_pattern = r'<link\b[^>]*href="/scores/community/campus\.css(?:\?[^\"]*)?"[^>]*>'
        script_pattern = r'<script\b[^>]*src="/scores/community/campus-nav\.js(?:\?[^\"]*)?"[^>]*></script>'
        text = re.sub(css_pattern, lambda match:css, text, count=1) if re.search(css_pattern,text) else text.replace('</head>',css+'</head>',1)
        edition_pattern = r'<link rel="stylesheet" href="/scores/edition\.css(?:\?v=[a-f0-9]+)?">'
        text = (re.sub(edition_pattern, shared_styles(), text, count=1) if re.search(edition_pattern,text)
                else text.replace('</head>',shared_styles()+'</head>',1))
        text = re.sub(r'<link rel="stylesheet" href="/scores/community/soundscape\.css[^"]*"><script src="/scores/community/soundscape\.js[^"]*" defer></script>', '', text)
        text = re.sub(script_pattern, lambda match:script+instrument, text, count=1) if re.search(script_pattern,text) else text.replace('</head>',script+instrument+'</head>',1)
        path.write_text(text,encoding='utf-8',newline='\n')

def prepare_works(works, roster_data, parts):
    """Derive public search metadata from the same observed file and roster index."""
    rosters={w['slug']:w for w in roster_data['works']}
    search_aliases=roster_data.get('searchAliases',{})
    family_by_instrument={}
    for family,names in roster_data['families'].items():
        for name in names:
            family_by_instrument.setdefault(name,family)
    for w in works:
        w['roster']=rosters[w['slug']]['lines']
        assert len(parts[w['slug']])==w['partCount']
        # The filename index lacks per-ZIP attribution for works with several downloads.
        w['melody']=melody_variants(parts[w['slug']], infer_pairs=len(w['parts']) == 1)
        w['variants']=part_formats(w['melody'])
        observed=[label for r in w['roster'] for label in [r['label'],*instrument_terms(r['instruments'], search_aliases)] if label]
        families=[family_by_instrument[name] for r in w['roster'] for name in r['instruments'] if name in family_by_instrument]
        w['tags']=list(dict.fromkeys(w['tags']+observed+families+w.get('movements',[])))
    return works

def main():
    search_han.build(REPO)
    works=json.loads((SCORES/'data/works.json').read_text())
    source_data=json.loads((SCORES/'data/sources.json').read_text())
    opens=source_data['openScores']; sources=source_data['sources']
    all_slugs=[w['slug'] for w in [*works,*opens]]
    assert len(all_slugs)==len(set(all_slugs)) and all(re.fullmatch(r'[a-z0-9-]+', s) for s in all_slugs)
    assert all(w['rightsBasis'] and w['version'] and sum(x['count'] for x in w['parts'])==w['partCount'] for w in works)
    assert all(('公版' in w['license'] or w['license'].startswith(('CC BY ','CC BY-SA '))) and w['source'] and w['pages'] for w in opens)
    roster_data=json.loads((SCORES/'tools/rosters.json').read_text())
    parts=window_json(SCORES/'parts-index.js')
    prepare_works(works,roster_data,parts)
    summary={ 'works':[{k:w[k] for k in ('slug','title','composer','ensemble','tags','variants','quality','rights','kind','partCount')} for w in works] }
    (SCORES/'data.json').write_text(json.dumps(summary,ensure_ascii=False,indent=2)+'\n')
    sections = json.dumps([w['slug'] for w in works])
    (SCORES/'legacy-links.js').write_text('const scoreSlugs = '+sections+';\nconst oldSlug = location.hash.slice(1);\nif (scoreSlugs.includes(oldSlug)) location.replace("/scores/work/" + oldSlug + "/");\n')
    focus=[w for w in works if w['priority']<999]
    desc='高校民族乐团的简谱与总谱资源。查秦兵马俑、太阳颂、五声组曲等整曲合订本和固定调、首调独立分谱，查官方谱源及编制工具。'
    links='<div class="hero-actions">'+anchor('/scores/library/','查民乐简谱分谱','button primary')+anchor('/scores/sources/','找官方总谱','button')+'</div>'
    note=f'<aside class="hero-note"><h2>谱库收录</h2><p><strong>{len(works)} 个简谱版本</strong> · {sum(w["partCount"] for w in works):,} 份独立分谱</p><p>{len(opens)} 份开放谱本 · {len(sources)} 条原机构入口</p></aside>'
    search = '<form class="site-search" method="get" action="/scores/search/"><label for="home-q">搜索谱库</label><div><input id="home-q" name="q" type="search" maxlength="180" placeholder="曲名、作曲家、乐器或机构"><button class="button primary" type="submit">搜曲谱</button></div></form>'
    home=hero('高校民族乐团乐谱资源','找谱、看编制、准备排练','查找民族管弦乐简谱、民乐与中西混编曲目。按曲目核对谱种、声部、版次和原谱来源。',search+links,note)
    home+=block('大型作品与分乐章套谱',grid([work_card(w,False) for w in focus])+f'<p class="actions">{anchor("/scores/library/","查看全部已发布简谱","button")}</p>')
    home+=block('练团与制谱',grid([
        card('免费谱库','查看具体版次和许可，直接到原站获取公版及开放总谱。','/scores/open/'),
        card('按乐器找分谱','用乐器名找到曲目，再核对乐章、简谱版本和实际页数。','/scores/instruments/'),
        card('编制与自适应编曲','检查现有编制的声部覆盖，或导入 MusicXML 试配。','/scores/tools/'),
        card('排练与校谱','从选曲、发谱、翻页到修订交接，使用可打印验收清单。','/scores/guides/'),
        card('民乐与中西混编','查看《大东北我的家乡》的三个编制和《La La Land》案例。','/scores/arrangements/'),
        card('高校共建','准备试奏反馈、校谱记录或原创编配合作草稿。','/scores/tools/cooperation/'),
    ]))
    output('/scores/','高校民乐简谱与民族管弦乐总谱',desc,home,script='/scores/legacy-links.js',schema={'@context':'https://schema.org','@type':'WebSite','name':TITLE,'url':BASE+'/scores/'})
    edition_data, publication = score_publication.read(works)
    search_aliases=roster_data.get('searchAliases',{})
    import campus_repertoire
    import orchestra_contributions
    contributions = orchestra_contributions.publication_records(REPO)
    orchestras, programmes = campus_repertoire.collect(REPO, contributions)
    work_programmes = campus_repertoire.work_programmes(sys.modules[__name__], works, orchestras, programmes)
    work_pages(works,parts,publication,search_aliases,work_programmes)
    instruments_page(works,roster_data['families'],search_aliases,licensed_arrangements.collection_records())
    open_pages(opens)
    licensed_arrangements.build(sys.modules[__name__])
    source_page(sources)
    score_publication.build(sys.modules[__name__], edition_data)
    score_sync_jiumeng.build(sys.modules[__name__])
    jiumeng_full_scores.build(sys.modules[__name__])
    search_page(works,opens,sources,edition_data)
    library_works = sort_library_works(works)
    for key,title,copy,subset in [('/scores/library/','专业谱库','查找已发布简谱，按乐器与版本筛选。久梦总谱设有独立的内部参考入口。',library_works),
                                 ('/scores/arrangements/','民乐与中西混编案例','按同一作品的不同编制比较谱件数量和交付形式。', [w for w in works if w['kind']=='编配版本'])]:
        link=f'<div class="hero-actions">{anchor(jiumeng_full_scores.ROUTE,"久梦总谱 · 内部参考","button primary")}{anchor("/scores/instruments/","按乐器找分谱","button")}</div>' if key=='/scores/library/' else ''
        output(key,title,copy+' 包含固定调和首调分谱、合订本及实际登记的简谱或五线谱总谱。',hero('曲目与版本',title,copy,link)+score_community.access_notice()+
            filtered([work_card(w) for w in subset],[w['kind'] for w in subset],[w['ensemble'] for w in subset],extra_filters=[('format','谱面版本',[v for w in subset for v in w['variants']]+list(dict.fromkeys(full_score_label(w,conductor=True) for w in subset if w['fullScores'])))]),script='/scores/filters.js')
    import orchestra_showcase
    orchestra_showcase.build_showcase(sys.modules[__name__], contributions)
    score_community.build_community(sys.modules[__name__])
    import score_experience
    score_experience.build_experience(sys.modules[__name__],works,opens,sources)
    import performance_calendar
    campus_repertoire.build(sys.modules[__name__], orchestras, programmes)
    performance_calendar.build(sys.modules[__name__])
    campus_community.build(sys.modules[__name__], contributions)
    import study_resources
    study_resources.build(sys.modules[__name__])
    refresh_shared_shell()
    write_sitemap()
    print(f'{len(works)} protected works, {len(opens)} open editions, {len(sources)} catalogue entries, {len(GENERATED_PAGES)} indexable pages')
if __name__=='__main__':
    main()
