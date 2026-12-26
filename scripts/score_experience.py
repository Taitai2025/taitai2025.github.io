"""Public-facing catalogue experience. All data passed here is already public."""
from html import escape
from hashlib import sha256
import json
import re
from urllib.parse import urlencode
import score_community
import licensed_arrangements


def build_experience(api, works, opens, sources):
    records = []
    for work in works:
        records.append({
            'id': 'work:' + work['slug'], 'slug': work['slug'], 'kind': '已发布简谱',
            'title': work['title'], 'url': api.get_details(work), 'composer': work['composer'] or '署名待补录',
            'ensemble': work['ensemble'], 'format': '简谱分谱' + ('、独立'+api.full_score_label(work) if work['fullScores'] else ''),
            'version': work['version'], 'partCount': work['partCount'],
            'instruments': list(dict.fromkeys(n for line in work['roster'] for n in line['instruments'])),
            'movements': work.get('movements', []), 'summary': work['summary'],
            'access': '需密码 · 联系维护者', 'quality': work['quality'],
            'rehearsal': '尚未登记实际试奏', 'variants': work['variants'],
        })
    for work in opens:
        records.append({
            'id': 'open:' + work['slug'], 'slug': work['slug'], 'kind': '原站开放谱本',
            'title': work['title'], 'url': api.get_open(work), 'composer': work['composer'],
            'ensemble': work.get('format', '按原谱核对'), 'format': work.get('format', '按原谱核对'),
            'version': work['edition'], 'partCount': None, 'instruments': work.get('instruments', []), 'movements': [],
            'summary': work.get('details', ''), 'access': '到原站获取',
            'quality': '来源及谱种已登记', 'rehearsal': '移植或改编需另行准备', 'variants': [],
        })
    records.extend(licensed_arrangements.collection_records())
    (api.SCORES / 'collection-index.json').write_text(json.dumps({'schemaVersion': 1, 'records': records}, ensure_ascii=False, indent=2) + '\n')

    def link(url, text, cls=''):
        return api.anchor(url, text, cls)

    def quick(query):
        return link('/scores/search/?' + urlencode({'q': query}), query, 'quick-link')

    featured = [w for w in works if w['priority'] < 999][:6]
    tiles = []
    for i, w in enumerate(featured):
        label = '分乐章套谱' if len(w.get('movements', [])) > 1 else '整曲与独立分谱'
        tiles.append(f'''<article class="edition-card tone-{i % 3}" data-collection-card>
          <div class="edition-art" aria-hidden="true"><span>{escape(w['title'][:4])}</span><i></i><i></i><i></i><i></i></div>
          <div class="edition-content"><p class="eyebrow">{escape(w['ensemble'])}</p>
            <h3>{link(api.get_details(w), w['title'])}</h3><p>{escape(w['summary'])}</p>
            <div class="edition-meta"><span>{w['partCount']:,} 份分谱</span><span>{label}</span></div>
            <div class="edition-actions">{link(api.get_details(w), '查看版本与声部', 'text-link')}</div>
          </div></article>''')
    spotlight = works[0]
    if featured:
        spotlight = featured[0]
    orchestras = json.loads((api.SCORES / 'orchestras/data.json').read_text(encoding='utf-8'))['orchestras']
    orchestra_tiles = []
    for orchestra in orchestras[:2]:
        route = '/scores/orchestras/' + orchestra['slug'] + '/'
        photo = orchestra['hero']
        name = ' · '.join(value for value in (orchestra.get('shortName'), orchestra.get('nickname')) if value)
        region = ' · '.join(value for value in (orchestra.get('country'), orchestra.get('city')) if value)
        orchestra_tiles.append(f'''<article class="orchestra-home-feature"><a class="orchestra-home-image" href="{escape(route)}"><img src="{escape(photo['src'])}" width="{photo['width']}" height="{photo['height']}" loading="lazy" decoding="async" alt="{escape(photo['alt'])}"></a><div><p class="eyebrow">{escape(region)}</p><h3>{escape(orchestra['name'])}</h3><p class="orchestra-home-name">{escape(name)}</p><p>{escape(orchestra['summary'])}</p><div class="actions">{link(route, '走进 ' + orchestra['shortName'], 'button primary')}</div></div></article>''')
    home = f'''<section class="home-hero"><div class="frame home-grid">
      <div class="home-intro"><p class="eyebrow"><span class="small-rule"></span>为高校民族乐团而建</p>
        <h1>好作品，<br>从一份好谱开始。</h1>
        <p class="home-lede">查找民乐简谱、民族管弦乐总谱与中西混编作品。<br class="desktop-break">选对版本，核对编制，把时间留给音乐。</p>
        <form class="home-search" method="get" action="/scores/search/">
          <label class="sr-only" for="home-q">搜索曲名、乐器、谱式或机构</label>
          <svg viewBox="0 0 24 24" aria-hidden="true"><circle cx="10.5" cy="10.5" r="6.5"/><path d="m15.5 15.5 5 5"/></svg>
          <input id="home-q" name="q" type="search" maxlength="180" placeholder="曲名、乐器、谱式或机构" autocomplete="off">
          <button class="button primary" type="submit">找谱</button>
        </form>
        <div class="quick-search"><span>试试</span>{quick('秦兵马俑')}{quick('高音笙 首调')}{quick('拉德茨基')}</div>
        <div class="home-directions">{link('/scores/library/', '浏览已发布简谱', 'text-link')}{link('/scores/sources/', '查找官方总谱来源', 'text-link')}</div>
      </div>
      <aside class="hero-feature"><div class="feature-top"><span>曲目精选</span><span>民族管弦乐</span></div>
        <div class="feature-art" aria-hidden="true"><div class="string-lines"><i></i><i></i><i></i><i></i><i></i><i></i></div><span class="feature-character">乐</span><span class="feature-seal">合奏</span></div>
        <div class="feature-bottom"><p>从声部到整曲，统一管理用谱</p><h2>{link(api.get_details(spotlight), spotlight['title'])}</h2><span>{spotlight['partCount']:,} 份独立分谱 · 固定调 / 首调</span></div>
      </aside>
    </div></section>
    <section class="stat-band" aria-label="谱库实际收录"><div class="frame stat-grid">
      <div><strong>{len(works)}</strong><span>已发布简谱版本</span></div><div><strong>{sum(w['partCount'] for w in works):,}</strong><span>独立分谱文件</span></div>
      <div><strong>{len(opens)}</strong><span>原站开放谱本</span></div><div><strong>{len(sources)}</strong><span>官方与馆藏入口</span></div>
    </div></section>
    <section class="shell home-section"><div class="section-heading"><div><p class="eyebrow">从熟悉的作品开始</p><h2>大型作品与分乐章套谱</h2></div>{link('/scores/library/', '查看全部简谱', 'text-link')}</div>
      <div class="edition-grid">{''.join(tiles)}</div><p class="section-caption">优先展示已有完整文件目录的大型作品。版本名称、文件核验与实际试奏记录分别列示。</p>
    </section>
    <section class="path-section"><div class="frame"><div class="section-heading"><div><p class="eyebrow">按这次排练的需要</p><h2>从这里，找到合适的谱</h2></div></div>
      <div class="path-grid">
        <a class="path-card" href="/scores/instruments/"><span class="path-symbol" aria-hidden="true">笙</span><h3>我想找某个声部</h3><p>按乐器进入曲目，核对首调、固定调和主旋律提示。</p><span class="text-link">按乐器找分谱</span></a>
        <a class="path-card" href="/scores/open/"><span class="path-symbol" aria-hidden="true">谱</span><h3>我想找免费原谱</h3><p>区分总谱、独奏谱和历史谱本，查看具体版本与取用方式。</p><span class="text-link">浏览开放谱本</span></a>
        <a class="path-card" href="/scores/tools/arrange/sections/"><span class="path-symbol" aria-hidden="true">合</span><h3>这次乐团人不齐</h3><p>导入 MusicXML / MXL，按实际席位试配，检查兼奏和翻页。</p><span class="text-link">打开分段试配</span></a>
        <a class="path-card" href="/scores/planner/"><span class="path-symbol" aria-hidden="true">选</span><h3>我在准备音乐会</h3><p>保存候选曲目、并排比较版本，整理曲序和排练备注。</p><span class="text-link">打开我的选曲单</span></a>
      </div></div></section>
    <section class="shell home-section"><div class="section-heading"><div><p class="eyebrow">原谱与改编，各有来处</p><h2>让找谱的路短一点</h2></div>{link('/scores/sources/', '全部总谱来源', 'text-link')}</div>
      <div class="resource-strip">
        <a href="/scores/sources/?q=香港中乐团"><span class="resource-monogram">港</span><div><h3>香港中乐团</h3><p>教育谱、经典作品与青年版本</p></div></a>
        <a href="/scores/sources/?q=新加坡"><span class="resource-monogram">新</span><div><h3>新加坡华乐团</h3><p>学校用谱与作品租借入口</p></div></a>
        <a href="/scores/open/"><span class="resource-monogram">典</span><div><h3>开放与历史谱本</h3><p>按原站许可和具体谱种取用</p></div></a>
      </div>
    </section>
    <section class="shell home-section"><div class="section-heading"><div><p class="eyebrow">认识演奏这些作品的人</p><h2>校园里，民乐正在发生</h2></div>{link('/scores/orchestras/', '高校乐团风采', 'text-link')}</div>
      <div class="orchestra-home-grid">{''.join(orchestra_tiles)}</div><p class="section-caption">当前收录 {len(orchestras)} 支高校乐团。介绍、照片与演出入口分别保留来源，也欢迎分享你们的校园故事。</p>
    </section>
    <section class="shell"><div class="cooperation-panel"><div><p class="eyebrow">把一次排练，变成下一版的进步</p><h2>一起把谱库做得更好</h2><p>记录小节、声部与版本，分享可复现的校谱问题；也欢迎原创编配与高校试用合作。</p></div><div class="actions">{link('/scores/tools/cooperation/', '准备反馈与合作资料', 'button primary')}{link('/scores/guides/rehearsal/', '查看排练指南', 'button')}</div></div></section>'''
    home += score_community.support_strip()
    api.output('/scores/', '高校民乐简谱与民族管弦乐总谱', '国乐谱汇：高校民族乐团简谱、总谱与分谱资源。按曲名、乐器和编制查找固定调与首调版本，比较选曲，使用 MusicXML 编配和排练工具。', home,
               script='/scores/legacy-links.js', schema={'@context':'https://schema.org','@type':'WebSite','name':'国乐谱汇','url':api.BASE+'/scores/'})
    # Refresh cached homepage styles whenever their content changes.
    home_path = api.SCORES / 'index.html'
    css_version = sha256((api.SCORES / 'experience.css').read_bytes()).hexdigest()[:12]
    home_path.write_text(home_path.read_text(encoding='utf-8').replace(
        'href="/scores/experience.css"',
        f'href="/scores/experience.css?v={css_version}"', 1,
    ), encoding='utf-8')

    planner = api.hero('选曲与排练', '我的选曲单', '把候选曲目放在一起，比较谱式与编制，再整理曲序和排练备注。')
    planner += '''<section class="shell planner-shell" id="programme-app"><noscript><p class="callout">选曲单使用浏览器本地保存，需要启用 JavaScript。曲目详情和下载入口仍可直接访问。</p></noscript>
      <div class="planner-toolbar"><div><h2>这一场，想演什么？</h2><p class="muted">清单只保存在当前浏览器。下载 JSON 可备份或带到另一台设备。</p></div><div class="actions"><a class="button primary" href="/scores/library/">继续选曲</a><button type="button" class="button" id="import-plan">导入清单</button><input id="plan-file" type="file" accept=".json,application/json" hidden></div></div>
      <div class="plan-fields"><label>清单名称<input id="plan-title" maxlength="80" placeholder="例如：春季专场候选曲目"></label><label>计划日期<input type="date" id="plan-date"></label><label class="plan-notes">整体备注<textarea id="plan-notes" rows="2" maxlength="2000" placeholder="演出主题、到场编制或排练安排"></textarea></label></div>
      <div class="planner-summary" id="plan-summary" role="status"></div><div id="plan-list"></div>
      <div class="plan-bottom actions"><button type="button" class="button primary" id="compare-plan">比较所选版本</button><button type="button" class="button" id="export-plan">备份清单 JSON</button><button type="button" class="button" id="export-plan-csv">导出曲目表 CSV</button><button type="button" class="button" id="print-plan">打印选曲单</button></div>
      <p class="meta">请按本团实际演奏的版本填写时长。选曲单里可保存曲目信息和排练备注。乐谱文件和使用说明在各曲详情页。</p>
    </section><dialog class="comparison-dialog" id="compare-dialog" aria-labelledby="compare-heading"><div class="dialog-heading"><h2 id="compare-heading">曲目与版本对照</h2><button type="button" class="button" id="close-comparison">关闭</button></div><div id="comparison-content" class="table-wrap"></div><p class="meta">比较版本时，请逐项核对文件目录和原谱中的声部分工，再决定哪些分谱适合本团使用。</p></dialog>'''
    api.output('/scores/planner/', '我的选曲单与版本比较', '保存候选曲目，比较民族管弦乐与民乐混编版本，填写曲序、时长和排练备注，导出备份与可打印选曲单。', planner, index=True)

    about = api.hero('使用说明', '从找谱，到发谱', '给乐团谱务、指挥和演奏员的一份简明使用指南。')
    about += '''<section class="shell"><div class="cards two">
      <article class="card"><h2>已发布简谱</h2><p>进入曲目详情，先确认作品、编制和版本。合订本汇集各声部分谱，独立分谱可按声部打开。需要指挥总谱时，请查看单列的总谱文件。</p><p>分谱索引可查固定调、首调、带或不带主旋律提示，以及乐章和实际页数。已有口令资料沿用原领取方式。</p><a href="/scores/library/">浏览专业谱库</a></article>
      <article class="card"><h2>开放谱本与总谱导航</h2><p>开放谱库按谱种和出处整理，可查历史工尺谱、古琴减字谱和西洋管弦乐总谱。找现代民乐分谱时，可以到专业谱库按乐器查。</p><p>原站提供免费下载。改编、分享或商用前，请查看这一版谱本的使用许可。</p><a href="/scores/sources/">查看原机构入口</a></article>
      <article class="card" id="sound"><h2>声游七境</h2><p>从首页「声游七境」或页首的声波图标进入。轻点画中景物，或滑过五个音键。手机上快速横划画面可以换景，键盘可用左右方向键换景，用 1、2、3、5、6 演奏。</p>
      <p>想让画卷自己走下去，可以打开「七景连播」再点播放。设置里能开关环境声、停下动效、隐藏界面或复制本景链接。</p>
      <a href="/scores/#listen">打开画卷</a></article>
      <article class="card"><h2>从试奏到听辨</h2><p>在首页点「试乐器」，或在画中点右上方的乐器名。先用手指碰一碰乐器上的光点，再试试跟练。青色光点提示下一音，听辨时先听一遍，凭耳朵找音。</p>
      <p>「录一段」只记下按键、力度和时长，每段最多 60 秒或 320 次落指，以先到为准。每件乐器各留一段，存在当前浏览器。可以回到画中重听，或点两次「清除」删除。更换设备或清空浏览器数据后无法恢复。</p>
      <a href="/scores/?scene=spring&amp;study=step#listen">从五根筝弦开始</a></article>
      <article class="card"><h2>画里的声音</h2><p>七景配乐与环境声由 Sound 生成。演奏音色从这些声音中剪辑、变调而来，画面随音量、频谱和触点变化。网站不调用麦克风。画中的声音与各校乐团的现场录音分开标示。</p>
      <p>图上的触点和奏法经过简化，竹笛降八度试听，鼓乐的数字键对应五种敲法。赏听页收录演奏与讲解的原站链接，也能按乐器查找本站的演出和曲谱。</p>
      <a href="/scores/?scene=snow&amp;study=listen#listen">听古琴，读《流水》</a></article>
      <article class="card"><h2>字与画</h2><p>首页沿用个人主页的鸿雷行书题字。乐团故事用霞鹜文楷，标题用思源宋体，画卷题字用马善政，演出日期用 Cormorant Garamond。</p><p>七幅动态画卷、可试奏的乐器插图和随音乐起伏的金线为本站制作。演出照片的出处标在各校档案中。</p><a href="/scores/fonts/credits.txt">字体来源与许可</a></article>
      <article class="card"><h2>选曲单与版本比较</h2><p>在曲目卡片或详情页点击“加入选曲单”。选曲单可调整曲序、记录时长和备注、比较最多四个版本，并导出 JSON、CSV 或打印。</p><p>清单保存在当前浏览器。想发给团员或换设备继续整理，可下载 JSON 备份，再在另一台设备导入。清除浏览器数据前也请先备份。</p><a href="/scores/planner/">打开我的选曲单</a></article>
      <article class="card"><h2>按手头的材料选择工具</h2><ul><li>想看看本团能演哪些曲子？打开<a href="/scores/tools/">编制适配</a>，勾选到场乐器，查看缺少或待核的声部。</li><li>已有 MusicXML 总谱，想分配整曲声部？打开<a href="/scores/tools/arrange/">整曲试配</a>，载入原谱，填写演奏席位后计算。</li><li>遇到分段缺席、兼奏或翻页？打开<a href="/scores/tools/arrange/sections/">分段编配</a>，按段填写演奏员和实际分页。</li></ul><p>试配结果用于排练前核对。发谱前请对照原谱检查实音、音域、奏法与音乐层次，再由实际演奏员试奏。</p></article>
    </div></section>
    <section class="shell"><div class="section-head"><h2>怎样读懂版本与质量信息</h2></div><div class="table-wrap"><table><thead><tr><th>页面信息</th><th>表示什么</th><th>还应检查什么</th></tr></thead><tbody>
      <tr><th>版本名称</th><td>原交付件使用的版号与名称。</td><td>同时查看“实际排练”记录，确认哪些乐章或段落已经试奏。</td></tr>
      <tr><th>文件核验</th><td>文件身份、数量、格式或相应清单的核对记录。</td><td>逐音内容校勘和现场排练分别记录。</td></tr>
      <tr><th>已知问题</th><td>来源记号、声部、分页或其他仍需确认的事项。</td><td>发谱前核对这些位置是否影响本团排练。</td></tr>
      <tr><th>实际排练</th><td>只记录已有依据的试奏情况。</td><td>没有试奏记录时，可先用本团编制试排重点段落，并把日期、范围和问题补入记录。</td></tr>
    </tbody></table></div></section>
    <section class="shell"><div class="cards two"><article class="card"><h2>发现错音或下载问题</h2><p>请写明曲名、版本、乐章、小节和声部，再描述谱面上的问题。如果打不开文件，请附上文件名和屏幕上的提示。可以先准备反馈草稿，再通过邮件、微信或 QQ 发给维护者。</p><div class="actions"><a class="button" href="/scores/tools/cooperation/">准备反馈草稿</a><a class="button" href="/scores/tools/rehearsal/">排练验收清单</a></div></article>
      <article class="card"><h2>数据与隐私</h2><p>选曲单、排练勾选和已选乐器保存在当前浏览器。MusicXML 或 MXL 文件在本机处理。编配完成后，点“下载项目设置”或“下载设置”。下次可把设置 JSON 和同一份原谱一起导入。联系和投稿草稿可复制或下载，建议在关页前保存。</p><p>自愿打赏由微信支付或支付宝处理。需要查谱时，可以直接在本站联系维护者。外部资料按原发布机构的说明使用。</p></article></div></section>
    <section class="shell"><div class="callout"><h2>查阅近期更新与档案</h2><p>本站持续发布各校乐团档案、演出资料和经过核对的谱本版本，可从下方查看最新记录。</p><p><a href="/scores/updates/">版本动态</a> · <a href="/scores/events/programmes/">公开演出资料</a></p></div></section>
    <section class="shell"><div class="callout"><h2>历史更新 · 2026 年 11 月 29 日</h2><p>新增专门的高校乐团投稿、邮箱与微信/QQ联系、谱件查阅说明和自愿打赏入口；收录西北工业大学民乐队，补充 NMOU 年度活动与公开档案，并区分已发布谱件和正在复核的版本。</p><div class="actions"><a href="/scores/orchestras/">走进高校乐团</a><a href="/scores/updates/">查看版本动态</a><a href="/scores/contact/">联系维护者</a><a href="/scores/support/">支持本站</a></div></div></section>'''
    api.output('/scores/about/', '使用说明、版本与质量信息', '国乐谱汇使用说明：怎样找总谱与简谱、筛选声部、比较版本、备份选曲单、使用编配工具与反馈校谱问题。', about)

    # Hand-authored tool/guide pages use the same navigation and local planner.
    # Only replace the shell: each page keeps its own content and behaviour.
    for path in sorted(api.SCORES.rglob('index.html')):
        if '/archive/' in path.as_posix():
            continue
        # The two standalone concert players maintain their own styles and scripts.
        if path.relative_to(api.SCORES).parts[0] in ('review', 'winter-review'):
            continue
        text = path.read_text(encoding='utf-8')
        route = '/' + str(path.parent.relative_to(api.REPO)).replace('\\', '/') + '/'
        additions = []
        if '/scores/experience.css' not in text:
            additions.append('<link rel="stylesheet" href="/scores/experience.css">')
        if '/scores/experience.js' not in text:
            additions.append('<script src="/scores/experience.js" defer></script>')
        if '/scores/mark.svg' not in text:
            additions.append('<link rel="icon" type="image/svg+xml" href="/scores/mark.svg">')
        if additions:
            text = text.replace('</head>', '\n'.join(additions) + '\n</head>')
        text = re.sub(r'<header\b[^>]*class="site-header"[^>]*>.*?</header>', lambda m: api.head_links(route), text, count=1, flags=re.S)
        # Authored tools retain their specialised footer while gaining real contacts.
        if '/scores/contact/' not in text.split('</main>')[-1]:
            footer_links = '<nav class="shell community-footer-links" aria-label="联系与支持"><a href="/scores/contact/">联系与查阅</a><a href="/scores/orchestras/submit/">乐团投稿</a><a href="/scores/updates/">版本动态</a><a href="/scores/support/">支持本站</a></nav>'
            text = text.replace('</body>', footer_links + '</body>')
        if route == '/scores/tools/cooperation/':
            public_email = escape(score_community.config()['email'], quote=True)
            text = re.sub(r'data-draft="([^"]+)"(?: data-recipient="[^"]*")?', lambda match: f'data-draft="{match.group(1)}" data-recipient="{public_email}"', text)
            text = re.sub(r'<section class="tool-panel" aria-labelledby="direct-contact-title">.*?</section>', lambda match: score_community.cooperation_contacts(), text, count=1, flags=re.S)
            draft_version = sha256((api.SCORES / 'tools/drafts.js').read_bytes()).hexdigest()[:12]
            text = re.sub(r'src="(?:\.\./drafts\.js|/scores/tools/drafts\.js)(?:\?[^\"]*)?"', f'src="/scores/tools/drafts.js?v={draft_version}"', text)
        community_style = score_community.asset_url('community.css')
        if '/scores/community/community.css' in text:
            text = re.sub(r'href="/scores/community/community\.css(?:\?[^\"]*)?"', f'href="{community_style}"', text)
        else:
            text = text.replace('</head>', f'<link rel="stylesheet" href="{community_style}"></head>')
        path.write_text(text, encoding='utf-8')
