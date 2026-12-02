"""Build the public vault gate without plaintext catalogue data or passwords."""
from html import escape
import hashlib
import json

ROUTE = '/scores/library/jiumeng/'
TITLE = '久梦总谱 · 内部参考'
DESCRIPTION = '久梦总谱内部参考入口。请输入访问密码；谱子获取途径及使用详情请联系 UP 主久梦quq。'
GROUP = '内部参考入口'
VAULT_ROOT = ROUTE + 'vault/'
UP_PROFILE = 'https://space.bilibili.com/520186738/'


def read_config(site):
    config = json.loads((site.SCORES / 'library/jiumeng/preview.json').read_text(encoding='utf-8-sig'))
    if config != {'format': 'jiumeng-vault-v1', 'catalogue': 'vault/catalog.enc.json', 'sessionHours': 8, 'pdfjsVersion': '6.5.438'}:
        raise ValueError('The vault must use its pinned local assets and encrypted catalogue')
    return config


def render_gate(app_url=VAULT_ROOT + 'vault-app.mjs'):
    if not app_url.startswith(VAULT_ROOT + 'vault-app.mjs'):
        raise ValueError('The gate must use its local vault module')
    return f'''<section class="jfs-gate" data-jm-gate-panel><div class="shell">
<nav class="jfs-gate-breadcrumb" aria-label="当前位置"><a href="/scores/library/">国乐谱汇</a><span aria-hidden="true">/</span><span>久梦总谱</span></nav>
<div class="jfs-gate-layout"><div class="jfs-gate-intro"><p class="eyebrow">国乐谱汇 · 内部参考</p><h1>久梦总谱</h1><p class="jfs-gate-lead">凭访问密码，进入内部参考目录。</p>
<div class="jfs-gate-notice"><p><strong>仅供内部参考；</strong>曲谱同步素材来自久梦quq；如需了解谱子获取途径及使用详情，请联系<a href="{UP_PROFILE}" target="_blank" rel="noopener">UP主久梦quq</a>。</p><p>作品权利归相关权利人所有。请勿公开转发。</p></div></div>
<section class="jfs-gate-card" aria-labelledby="jfs-gate-heading"><p class="jfs-gate-kicker">访问验证</p><h2 id="jfs-gate-heading">进入内部目录</h2>
<form data-jm-gate novalidate>
<label for="jfs-access-password">访问密码</label><input id="jfs-access-password" type="password" autocomplete="off" required maxlength="256" disabled aria-describedby="jfs-gate-help jfs-gate-status">
<button class="button primary" type="submit" disabled>进入总谱库</button><p id="jfs-gate-help">进入后可检索和预览总谱。PDF 仍使用原有打开密码。</p>
<p id="jfs-gate-status" role="status" aria-live="polite">正在准备访问入口…</p></form>
<noscript><p class="jfs-gate-noscript">此目录以加密方式保存在本站。请启用 JavaScript 后输入访问密码。</p></noscript>
<div class="jfs-gate-contact"><span>谱子获取途径及使用详情</span><a href="{UP_PROFILE}" target="_blank" rel="noopener">联系 UP 主久梦quq</a></div></section></div>
</div></section><div id="jm-reader" hidden></div><script type="module" src="{escape(app_url, quote=True)}"></script>'''


def build(site):
    read_config(site)
    def asset_url(path):
        file = site.SCORES / 'library/jiumeng' / path
        digest = hashlib.sha256(file.read_bytes()).hexdigest()[:12]
        return ROUTE + path + '?v=' + digest
    site.output(ROUTE, TITLE, DESCRIPTION, render_gate(asset_url('vault/vault-app.mjs')),
                active='/scores/library/', index=False,
                styles=tuple(asset_url(path) for path in ('catalog.css', 'vault/reader.css', 'vault/preview.css')))


def directory_link(site):
    return '<div class="hero-actions">' + site.anchor(ROUTE, TITLE, 'button primary') + '</div>'


def search_cards(site):
    """One generic portal card; private titles, BVs and file links stay encrypted."""
    attrs = site.filter_attr('久梦 总谱 内部参考 访问密码', GROUP, title=TITLE)
    yield site.card(TITLE, '仅供内部参考，验证访问密码后进入。谱子获取途径及使用详情请联系 UP 主久梦quq。',
                    ROUTE, badges=(GROUP,), meta='凭密码访问', attrs=attrs)
