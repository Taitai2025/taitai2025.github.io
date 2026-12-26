"""A public community front door, with real outbound discussions and draft intake."""
from hashlib import sha256
from html import escape
import json
from pathlib import Path
from urllib.parse import urlencode
import orchestra_showcase
import orchestra_contributions
import campus_forum
import score_community

ROOT = Path(__file__).resolve().parent.parent
BRAND = '国乐同台'
ENGLISH_BRAND = 'Guoyue Together'
DISCUSSIONS = 'https://github.com/Taitai2025/taitai2025.github.io/discussions'
NEW_TOPIC = DISCUSSIONS + '/new'

def e(value):
    return escape(str(value), quote=True)

def asset_url(name):
    path = ROOT / 'scores/community' / name
    return '/scores/community/' + name + '?v=' + sha256(path.read_bytes()).hexdigest()[:12]

def a(url, text, cls=''):
    return f'<a href="{e(url)}"'+(f' class="{e(cls)}"' if cls else '')+f'>{e(text)}</a>'

def heading(kicker, title, more=''):
    return f'<div class="campus-section-heading"><h2>{e(title)}</h2>{more}</div>'

def hub():
    body = '''<div class="campus-page"><section class="campus-banner"><div class="shell"><h1>高校民乐讨论区</h1><p class="campus-lede">聊选曲、配器和排练，分享各校的演出与故事。任何人都能阅读，登录 GitHub 后即可发帖和回复。</p><div class="actions">'''
    body += a(DISCUSSIONS+'/new/choose','发起新话题 ↗','button primary')+a('#recent-topics','读最近讨论','button')
    body += '</div></div></section><div class="shell">'+campus_forum.render()+'</div>'
    body += '<section class="campus-tinted"><div class="shell">'+heading('', '分享与投稿')+'''<div class="campus-three">
    <article><h3>曲谱与资源</h3><p>查阅曲谱国标和配器资料，也可以补充教程、谱源与练习工具。</p>'''+a('/scores/guides/study/','打开配器与制谱资料 →')+'<p>'+a('/scores/community/share/?type=resource#share-draft','整理资源分享 →')+'''</p></article>
    <article><h3>演出信息</h3><p>各团可提供日期、场地、节目与海报，由站主整理发布。</p>'''+a('/scores/campus-events/','各校演出和资料征集 →')+'<p>'+a('/scores/events/#submit','全国演出日历与线索 →')+'''</p></article>
    <article><h3>乐团介绍</h3><p>介绍你们的声部、排练和校园故事，配上有图注、可展示的真实照片。</p>'''+a('/scores/orchestras/submit/','提交乐团介绍 →')+'''</article></div></div></section>'''
    body += '<section class="shell"><div class="campus-callout"><div><h2>如何参与</h2><p>写清上下文与出处。也可以先读原有的公开问答，或者用模板整理后再投稿。</p></div><div class="actions">'+a('/scores/community/participate/','阅读参与指南','button')+a(DISCUSSIONS+'/categories/q-a','阅读公开问答 ↗')+a(NEW_TOPIC+'?category=show-and-tell','发布通用资源 ↗')+'</div></div></section></div>'
    return body

def share():
    f = score_community.field
    recipient = score_community.config()['email']
    fields = '<label class="community-field"><span>分享类型</span><select name="分享类型" data-share-type><option>公开资源</option><option>演出线索</option><option>排练经验</option><option>谱件勘误</option><option>社区建议</option></select></label>'
    fields += f('标题或作品名称','作品名称',required=True,maximum=160,placeholder='用一句话说明你想分享的内容')
    fields += '''<label class="community-field" data-share-source><span>公开来源链接 <span class="community-required" data-share-link-required>必填</span></span>
    <textarea name="公开来源链接" rows="2" maxlength="1600" required aria-describedby="share-link-help" placeholder="每行填一个网页地址"></textarea>
    <small id="share-link-help">请贴上谱本、教程或演出公告的原网页。</small></label>'''
    fields += f('想分享的内容','内容简介',required=True,rows=4,maximum=2400,placeholder='演出可写时间、地点和节目。分享排练经验时，讲讲你们的编制和具体做法。')
    fields += f('出处、署名和分享范围','来源与分享范围',required=True,rows=3,maximum=1200,placeholder='自己的经验可以写上昵称。引用资料时，请写明作者或乐团、版本和使用说明。')
    fields += f('回复方式（仅发送给维护者，可选）','回复方式',maximum=240,placeholder='邮箱或其他方便联系你的方式',private=True)
    fields += '<label class="community-confirm"><input type="checkbox" name="来源确认" value="已确认公开来源与分享范围" required><span>我已写明出处和分享范围，可以按上面的说明分享。</span></label>'
    template = '分享类型：\n标题：\n公开来源链接（公开资料和演出请填写）：\n想分享的内容：\n出处、署名和分享范围：\n回复方式（邮件投稿时可选）：\n'
    mail = score_community.mailto(BRAND+' · 资源分享与交流',template)
    return '''<div class="campus-page"><section class="campus-banner compact"><div class="shell"><h1>分享资料与排练经验</h1><p class="campus-lede">分享你找到的谱、学校的演出，或乐团排练里用过的办法。也欢迎告诉我们哪一版谱、哪个小节需要更正。</p><div class="actions">'''+a(NEW_TOPIC+'?category=show-and-tell','到 GitHub 发帖','button primary')+a(mail,'用邮件投稿','button')+'''</div></div></section><section class="shell campus-share-grid"><div>
    <form id="share-draft" class="community-form" data-community-draft="资源分享与交流" data-recipient="'''+e(recipient)+'''" action="#share-draft"><fieldset disabled><legend>写一份分享草稿</legend><p>填好后，可以复制草稿到讨论区，也可以用邮件发送。填写的回复方式只放进邮件草稿。</p>'''+fields+'''<button hidden class="button primary" type="submit" data-draft-submit>整理分享草稿</button></fieldset>'''+score_community.draft_output(public=True)+'''</form><noscript><p>可直接使用上方邮件入口，或下载下方模板填写后发送。</p></noscript>
    </div><aside class="campus-share-aside"><h2>怎样让大家找到原资料</h2><ol><li>引用谱本、教程或海报时，贴上作者、学校、乐团或出版社的原网页。</li><li>分享节目单时，写清是完整节目单还是选摘。</li><li>演出安排有变化时，欢迎补上主办方的新公告。</li></ol><p>发帖时可以用昵称。私人联系方式请填在“回复方式”栏，团内资料和口令可沿用乐团自己的联系渠道。</p>'''+a('/scores/community/share-template.txt','下载 TXT 分享模板','button')+'''<p class="campus-note">'''+a('/scores/contact/','邮箱、微信与 QQ')+''' · '''+a('/scores/community/participate/','了解整理与收录')+'''</p></aside></section><section class="shell"><div class="campus-callout"><div><h2>希望大家一起讨论？</h2><p>把草稿贴到讨论区，大家可以在同一帖下交流和补充。适合收录的资料会整理到对应的曲目或演出页。</p></div>'''+a(NEW_TOPIC,'打开新话题 ↗','button primary')+'''</div></section></div>'''

def participate():
    return '''<div class="campus-page"><section class="campus-banner compact"><div class="shell"><h1>参与指南</h1><p class="campus-lede">演奏者、指挥、老师、编配者和刚加入乐团的同学，都可以带着自己的经验加入。</p></div></section><section class="shell campus-guide"><article><h2>投稿与收录流程</h2><ol class="campus-steps"><li><strong>找到合适的入口</strong><p>想听听大家的意见，发起公开讨论；分享资料，可使用分享草稿；乐团介绍可以到投稿页整理。</p></li><li><strong>把事实和经验说清楚</strong><p>资料写明作者、版本和原站；排练经验注明编制与使用场景；照片附上活动名、日期和摄影署名；只知道月份时写到月份就好。</p></li><li><strong>让讨论可以继续</strong><p>有补充或更正，可以接着在原帖回复，让后来的人也能看到来龙去脉。</p></li><li><strong>资料整理到哪里</strong><p>核对过的资料会整理到对应的曲目、演出或乐团页，并附上原出处。你也可以随时补上新的节目单或更正。</p></li></ol></article><aside><h2>讨论约定</h2><ul><li>讨论作品与做法，尊重不同水平和编制的乐团。</li><li>引用别人的内容时保留署名与出处。</li><li>演出信息写明主办方，资源分享说明使用范围。</li><li>需要更正或移除内容，可联系维护者并附页面链接。</li></ul><div class="actions">'''+a(NEW_TOPIC,'发起讨论 ↗','button primary')+a('/scores/community/share/','分享资源','button')+'''</div><p class="campus-note">登录 GitHub 后可以发帖和回复。投稿也可以发邮件，或通过微信、QQ 联系。</p>'''+a('/scores/contact/','查看联系方式 →')+'''</aside></section></div>'''

def home(api, contributions):
    showcase = json.loads((api.SCORES/'orchestras/data.json').read_text(encoding='utf-8'))
    entries = showcase['orchestras']
    known = {item['slug'] for item in entries}
    additions = {slug: record for slug, record in orchestra_contributions.publication_records(
        api.REPO, records=contributions).items() if slug not in known and record['profile']['state']=='ready'}
    profiles = [(item['slug'], item) for item in entries]
    profiles.extend((slug, record['profile']) for slug, record in additions.items())
    selections = orchestra_showcase.ensemble_photographs(entries, additions, 'hero')
    photos = {entry['slug']: image for entry, image in selections}
    # Keep the cover, cards and all programme selectors in directory order.
    titles = {slug: profile['name'] for slug, profile in profiles}
    sequence = [({**entry, 'shortName': titles[entry['slug']]}, image)
                for entry, image in selections]
    photo = orchestra_showcase.photo_story_html(sequence, identifier='campus-home-photos',
              label='高校乐团演出照片', extra_class='campus-hero-photo')
    quick = ''.join(a('/scores/search/?'+urlencode({'q':q}),q) for q in ['秦兵马俑','高音笙 首调','拉德茨基'])
    invitation = '补充本团资料' if showcase.get('pilotOnly') else '让你的乐团加入'
    body = f'''<div class="campus-page playbill">
    <section class="stage" aria-labelledby="front-title">
      <div class="stage-title"><h1 id="front-title"><span class="sr-only">{BRAND}</span><img src="/scores/wordmark.svg" width="3820" height="995" alt="" aria-hidden="true"></h1>
      <p class="campus-platform">全球高校民族乐团共建平台</p>
      <div class="stage-listen" hidden></div></div>
      {photo}
      <canvas class="stage-strings" aria-hidden="true"></canvas>
    </section>
    <div class="shell front-index">
      <div class="front-search">
        <form method="get" action="/scores/search/" role="search">
          <label for="home-q">查找曲谱</label>
          <input id="home-q" name="q" type="search" maxlength="180" placeholder="曲名、作曲家或乐器">
          <button type="submit" aria-label="搜索曲谱"><svg width="25" height="25" viewBox="0 0 24 24" aria-hidden="true"><circle cx="10" cy="10" r="7.25"/><path d="m15.5 15.5 6 6"/></svg></button>
        </form>
        <div class="front-examples"><span>试试</span>{quick}</div>
      </div>
      <nav class="campus-four campus-hero-actions" aria-label="常用入口">
        <a href="/scores/events/">演出日历</a>
        <a href="/scores/repertoire-index/">各校演出曲目</a>
        <a href="/scores/community/">乐团讨论区</a>
        <a href="/scores/review/">音乐会审片室</a>
      </nav>
    </div>
    <section class="shell front-programme" aria-labelledby="next-shows">
      <div class="front-heading"><h2 id="next-shows">近期演出</h2>
        <nav><a href="/scores/campus-events/">校园演出</a><a href="/scores/events/">全部演出 <span aria-hidden="true">→</span></a></nav>
      </div>
      <div data-front-schedule><p class="meta"><a href="/scores/events/">按城市、日期和曲目查找近期演出</a></p></div>
    </section>
    <div id="listen"><noscript><section class="shell still-listen">
      <h2>声游七境</h2><p>七首网站配乐由 Sound 生成。开启 JavaScript 后还能在画里试奏和跟练。</p>
      <details><summary>弦上春山 · 古筝</summary><audio aria-label="弦上春山" controls preload="none" src="/scores/sound/spring.mp3"></audio></details>
      <details><summary>江南听雨 · 二胡</summary><audio aria-label="江南听雨" controls preload="none" src="/scores/landscape/audio/rain.mp3"></audio></details>
      <details><summary>端午竞渡 · 鼓乐</summary><audio aria-label="端午竞渡" controls preload="none" src="/scores/landscape/audio/dragon.mp3"></audio></details>
      <details><summary>秋野牧笛 · 竹笛</summary><audio aria-label="秋野牧笛" controls preload="none" src="/scores/landscape/audio/harvest.mp3"></audio></details>
      <details><summary>大漠驼铃 · 中阮</summary><audio aria-label="大漠驼铃" controls preload="none" src="/scores/landscape/audio/dunes.mp3"></audio></details>
      <details><summary>雪庭听琴 · 古琴</summary><audio aria-label="雪庭听琴" controls preload="none" src="/scores/landscape/audio/snow.mp3"></audio></details>
      <details><summary>上元灯市 · 琵琶</summary><audio aria-label="上元灯市" controls preload="none" src="/scores/landscape/audio/lantern.mp3"></audio></details>
    </section></noscript></div>'''
    tiles = []
    for slug, profile in profiles:
        route = '/scores/orchestras/' + slug + '/'
        image = photos.get(slug)
        photo_link = (f'<a class="campus-orchestra-photo" href="{route}" tabindex="-1" aria-hidden="true">'
                      f'{orchestra_showcase.photo_html(image)}</a>') if image else ''
        university = profile['university']
        name = profile['name']
        display = e(name)
        if name.startswith(university) and len(name)>len(university):
            display = e(university)+'<wbr>'+e(name[len(university):])
        tiles.append(f'<article class="campus-orchestra-card">{photo_link}<div>'
                     f'<p>{e(profile["city"])}</p><h3><a href="{route}">{display}</a></h3></div></article>')
    body += ('<section class="front-ensembles"><div class="shell"><div class="front-heading">'
             '<h2>高校乐团</h2><a href="/scores/orchestras/">乐团目录 <span aria-hidden="true">→</span></a></div>'
             '<div class="campus-orchestra-grid">'+''.join(tiles)+'</div></div></section>')
    catalogue = json.loads((api.SCORES/'collection-index.json').read_text(encoding='utf-8'))['records']
    versions = sum(x['kind']=='已发布简谱' for x in catalogue)
    opened = sum(x['kind']=='原站开放谱本' for x in catalogue)
    works = {w['slug']:w for w in json.loads((api.SCORES/'data/works.json').read_text(encoding='utf-8'))}
    body += f'''<section class="shell front-library">
        <div class="front-heading"><h2>国乐谱汇</h2><a href="/scores/library/">浏览谱库 <span aria-hidden="true">→</span></a></div>
        <div class="library-columns"><div>
        <p class="front-stat">{versions} 个简谱版本　·　{opened} 份开放谱本</p>
        <div class="campus-editions">'''
    for slug in ('taiyang-song','qin-bingmayong','qicai-zhihe'):
        if slug not in works:
            continue
        work = works[slug]
        body += (f'<article class="card"><h3><a href="/scores/work/{slug}/">{e(work["title"])}</a></h3>'
                 f'<p>{e(work["composer"])} <span>{work["partCount"]:,} 份分谱</span></p></article>')
    body += '</div></div><div class="library-index">'
    for url,title in [('library/','专业谱库'),('open/','免费谱库'),('sources/','官方总谱来源'),
                      ('library/jiumeng/','久梦总谱'),('instruments/','乐器与分谱'),('arrangements/','编配案例'),
                      ('guides/study/','配器与制谱资料'),('guides/','排练指南'),('tools/','排练工具'),
                      ('planner/','我的选曲单')]:
        body += a('/scores/'+url,title)
    body += f'''</div></div></section>
        <section class="front-end"><div class="shell">
          <div><h2>分享你们的乐团</h2><p>寄来一张舞台照、一份节目单，或一段乐团的故事。请附上照片的场次和署名。</p></div>
          <div class="actions">{a('/scores/orchestras/submit/',invitation,'button primary')}
          {a('/scores/orchestras/contribution-guide.md','投稿指南','text-link')}</div>
        </div></section></div>'''
    return body


def english_ensemble_links(api, contributions):
    """Use the same published profiles as the Chinese directory, without a second roster."""
    showcase=json.loads((api.SCORES/'orchestras/data.json').read_text(encoding='utf-8'))
    profiles={item['slug']:item for item in showcase['orchestras']}
    published=orchestra_contributions.publication_records(api.REPO,records=contributions)
    for slug,record in published.items():
        if slug not in profiles and record['profile']['state']=='ready':
            profiles[slug]=record['profile']
    cards=[]
    for slug,profile in profiles.items():
        english=f'<p lang="en">{e(profile["englishName"])}</p>' if profile.get('englishName') else ''
        cards.append(f'<article class="card"><h3><a href="/scores/orchestras/{e(slug)}/" lang="zh-CN" hreflang="zh-CN">{e(profile["name"])}</a></h3>{english}<p lang="zh-CN">{e(profile["city"])}</p><p class="meta">Profile in Chinese</p></article>')
    return '<div class="cards two" data-english-ensembles>'+''.join(cards)+'</div>'


def english_home(api, contributions):
    recipient=score_community.config()['email']
    mail = score_community.mailto(
        'Guoyue Together | University ensemble submission',
        'Ensemble and university:\nCity and country or region:\nOfficial website or public page:\n'
        'A short introduction in English or Chinese:\nConcert date, time zone, venue and programme if applicable:\n'
        'Public sources and permissions for any images or files:\nContact for follow-up:\n',
    )
    return f'''<div class="campus-page campus-english">
    <section class="campus-home"><div class="frame campus-home-grid"><div>
    <h1>{ENGLISH_BRAND}</h1><p class="campus-platform">A community for Chinese music at universities</p>
    <p class="campus-lede">Find scores, explore concert programmes and meet the students behind the music. Chinese orchestras, chamber groups and ensembles that play Chinese and Western instruments are welcome here.</p>
    <div class="actions">{a('#join','Contribute as an ensemble','button primary')}{a(DISCUSSIONS,'Open the discussion forum ↗','button')}</div>
    </div><aside class="campus-frontdesk"><a href="/scores/orchestras/"><div><strong>Meet the orchestras</strong><p>Profiles, photographs and performance archives (Chinese)</p></div><span aria-hidden="true">↗</span></a>
    <a href="/scores/events/" hreflang="zh-CN"><div><strong>Concert calendar</strong><p>Find Chinese music concerts by city and date. The calendar is in Chinese and uses UTC+8.</p></div><span aria-hidden="true">↗</span></a>
    <a href="/scores/campus-events/" hreflang="zh-CN"><div><strong>Campus notices and archives</strong><p>Find upcoming campus concerts and browse past performances. The listings are in Chinese.</p></div><span aria-hidden="true">↗</span></a></aside></div></section>
    <section class="shell"><h2>Find scores for your ensemble</h2><div class="campus-three" data-english-score-paths>
    <article><h3><a href="/scores/arrangements/licensed/" hreflang="zh-CN">Licensed numbered-notation scores</a></h3><p>Download numbered-notation (jianpu) editions with source and licence details (Chinese). Follow each edition’s stated terms.</p></article>
    <article><h3><a href="/scores/open/" hreflang="zh-CN">Open and historical score sources</a></h3><p>Find original editions at their source institutions (Chinese). Check the specific edition, licence and access conditions on the original site.</p></article>
    <article><h3><a href="/scores/library/" hreflang="zh-CN">Professional score catalogue</a></h3><p>Browse versions and instrument parts (Chinese). The PDFs require an access password; contact the maintainer to arrange access.</p></article>
    </div></section>
    <section class="shell"><h2>Ensembles in the directory</h2><p>Read each ensemble’s story in Chinese.</p>{english_ensemble_links(api, contributions)}</section>
    <section class="shell campus-guide" id="join"><article><h2>Contribute as an ensemble</h2><ol class="campus-steps"><li><strong>Introduce your ensemble</strong><p>Send your university, ensemble name, city and country or region, a short description and a public link. English and Chinese submissions are welcome.</p></li>
    <li><strong>Share a concert or programme</strong><p>Include your local date, time zone, venue, programme and a public event link. For images or files, include the photographer or author and permission for public display.</p></li>
    <li><strong>Keep your page current</strong><p>Send new concert notices, programme details or edits to the site owner. A maintainer checks the information and publishes updates.</p></li></ol></article>
    <aside><h2>Submission options</h2><div class="actions">{a(mail,'Submit by email','button primary')}{a('/scores/orchestras/contribution-guide.md','Read the submission guide (Chinese)','button')}</div><p class="campus-note">You can also write to <a href="mailto:{e(recipient)}" data-english-email>{e(recipient)}</a>.</p><p class="campus-note">The email template is in English. You can send your introduction in either English or Chinese.</p></aside></section></div>'''

def build(api, contributions):
    for route,title,description,body in [
        ('/scores/community/','高校民乐讨论区',BRAND+'汇集各高校的曲目与谱源、演出分享、演奏与排练、配器和民乐故事。',hub()),
        ('/scores/community/share/','分享资源、演出与排练经验','分享公开谱源、教程、演出线索与排练经验。保留来源，整理本机草稿后通过公开讨论或邮件发送。',share()),
        ('/scores/community/participate/','社区参与指南','了解如何参与'+BRAND+'讨论、分享资源、提交高校乐团资料与勘误，以及核对和收录的实际流程。',participate()),
    ]:
        is_forum = route=='/scores/community/'
        api.output(route,title,description,body,active='/scores/community/',script=score_community.asset_url('community.js'),
                   extra_script=asset_url('forum.js') if is_forum else '', styles=(asset_url('forum.css'),) if is_forum else (),
                   schema={'@context':'https://schema.org','@type':'WebPage','name':title,'url':api.BASE+route,'inLanguage':'zh-CN'})
    template=BRAND+' · 分享资料与排练经验\n\n分享类型：\n标题：\n公开来源链接（公开资料和演出请填写）：\n想分享的内容：\n出处、署名和分享范围：\n回复方式（邮件投稿时可选）：\n\n可以把草稿粘贴到讨论区，或发到 '+score_community.config()['email']+'。\n私人联系方式请随邮件发送。团内资料和口令可沿用你们自己的联系渠道。\n'
    (api.SCORES/'community/share-template.txt').write_text(template,encoding='utf-8',newline='\n')
    showcase = ROOT / 'scores/orchestras'
    photo_script = '/scores/orchestras/showcase.js?v=' + sha256((showcase / 'showcase.js').read_bytes()).hexdigest()[:12]
    photo_css = '/scores/orchestras/showcase.css?v=' + sha256((showcase / 'showcase.css').read_bytes()).hexdigest()[:12]
    lead = json.loads((showcase/'data.json').read_text(encoding='utf-8'))['orchestras'][0]['hero']
    api.output('/scores/','高校民族乐团社区 · 民乐总谱与简谱','国乐同台面向高校民族乐团、民乐重奏团和混编乐团。查找民族管弦乐总谱、简谱分谱、全国民乐演出和历年节目单，浏览各校乐团档案，交流选曲与排练经验。',home(api, contributions),script='/scores/legacy-links.js',extra_script=photo_script,styles=(photo_css,asset_url('cover.css')),schema={'@context':'https://schema.org','@type':'WebSite','name':BRAND,'alternateName':ENGLISH_BRAND,'url':api.BASE+'/scores/','inLanguage':['zh-CN','en']},
               social_image=(lead['src'], lead['alt'], lead['width'], lead['height']))
    api.output('/scores/en/','Chinese orchestral scores and university ensembles','Find Chinese orchestra scores, numbered-notation parts, concert listings and university ensemble profiles. A community for Chinese orchestras, chamber groups and mixed ensembles worldwide.',english_home(api,contributions),lang='en',schema={'@context':'https://schema.org','@type':'WebPage','name':ENGLISH_BRAND,'url':api.BASE+'/scores/en/','inLanguage':'en'},
               social_image=('/assets/images/music/nmou-archive-p-ustc-2023-heyinian-01.webp', 'University of Science and Technology of China student orchestra performing at Hefei Grand Theatre', 1800, 1201))
