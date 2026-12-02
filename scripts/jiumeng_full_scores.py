"""Build the public password portal, never the internal score catalogue.

Full catalogue data and the reader live in the separate server-backed Site.
The public build must work without access to that private data or any password.
"""
from html import escape
import hashlib
import json

ROUTE = '/scores/library/jiumeng/'
TITLE = '久梦总谱 · 内部参考'
DESCRIPTION = '久梦总谱内部参考入口。请输入访问密码；素材整理与使用详情请联系 UP 主久梦quq。'
GROUP = '内部参考入口'
PREVIEW_ORIGIN = 'https://guoyue-pdf-preview.yangshutai51.chatgpt.site'
UP_PROFILE = 'https://space.bilibili.com/520186738/'


def read_preview_origin(site):
    config = json.loads((site.SCORES / 'library/jiumeng/preview.json').read_text(encoding='utf-8-sig'))
    origin = config.get('origin')
    if origin not in (PREVIEW_ORIGIN, PREVIEW_ORIGIN + '/'):
        raise ValueError('The password form must submit to the dedicated internal reader service')
    return PREVIEW_ORIGIN


def render_gate(origin=PREVIEW_ORIGIN):
    if origin != PREVIEW_ORIGIN:
        raise ValueError('The password form must submit to the dedicated internal reader service')
    return f'''<section class="jfs-gate"><div class="shell">
<nav class="jfs-gate-breadcrumb" aria-label="当前位置"><a href="/scores/library/">国乐谱汇</a><span aria-hidden="true">/</span><span>久梦总谱</span></nav>
<div class="jfs-gate-layout"><div class="jfs-gate-intro"><p class="eyebrow">国乐谱汇 · 内部参考</p><h1>久梦总谱</h1><p class="jfs-gate-lead">凭访问密码，进入内部参考目录。</p>
<div class="jfs-gate-notice"><p><strong>仅供内部参考；</strong>曲谱同步素材来自久梦quq；如需了解素材整理与使用详情，请联系<a href="{UP_PROFILE}" target="_blank" rel="noopener">UP主久梦quq</a>。</p><p>作品权利归相关权利人所有。请勿公开转发。</p></div></div>
<section class="jfs-gate-card" aria-labelledby="jfs-gate-heading"><p class="jfs-gate-kicker">访问验证</p><h2 id="jfs-gate-heading">进入内部目录</h2>
<form method="post" action="{escape(origin, quote=True)}/auth/login">
<label for="jfs-access-password">访问密码</label><input id="jfs-access-password" type="password" name="password" autocomplete="current-password" required maxlength="256" aria-describedby="jfs-gate-help">
<button class="button primary" type="submit">进入总谱库</button><p id="jfs-gate-help">验证后可检索和预览总谱。PDF 仍使用原有打开密码。</p></form>
<div class="jfs-gate-contact"><span>素材整理与使用详情</span><a href="{UP_PROFILE}" target="_blank" rel="noopener">联系 UP 主久梦quq</a></div></section></div>
</div></section>'''


def build(site):
    css = site.SCORES / 'library/jiumeng/catalog.css'
    digest = hashlib.sha256(css.read_bytes()).hexdigest()[:12]
    site.output(ROUTE, TITLE, DESCRIPTION, render_gate(read_preview_origin(site)),
                active='/scores/library/', index=False,
                styles=(ROUTE + 'catalog.css?v=' + digest,))


def directory_link(site):
    return '<div class="hero-actions">' + site.anchor(ROUTE, TITLE, 'button primary') + '</div>'


def search_cards(site):
    """One generic portal card; titles, BVs and file links stay server-side."""
    attrs = site.filter_attr('久梦 总谱 内部参考 访问密码', GROUP, title=TITLE)
    yield site.card(TITLE, '仅供内部参考，验证访问密码后进入。素材整理与使用详情请联系 UP 主久梦quq。',
                    ROUTE, badges=(GROUP,), meta='凭密码访问', attrs=attrs)
