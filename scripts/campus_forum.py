"""On-site navigation for the public university music forum."""

import json
from html import escape
from pathlib import Path
from urllib.parse import quote

DISCUSSIONS = 'https://github.com/Taitai2025/taitai2025.github.io/discussions'
SNAPSHOT = Path(__file__).resolve().parent.parent / 'scores/community/forum-snapshot.json'
FEED = 'https://raw.githubusercontent.com/Taitai2025/taitai2025.github.io/forum-public-index/threads.json'
BOARDS = (
    ('stories', '分享我的民乐故事', '分享我的民乐故事', '从第一次拿起乐器，到一场至今记得的演出。'),
    ('scores', '曲目与谱源', '曲目与谱源', '选曲、用谱、版本、公开谱源与勘误。'),
    ('concerts', '演出分享', '演出分享', '时间地点、海报、节目单、现场与演出回看。'),
    ('practice', '演奏与排练心得', '演奏与排练心得', '交换练习方法、声部配合和排练实录。'),
    ('arranging', '配器与带团', '配器与带团', '讨论混编、分谱、教学与乐团组织。'),
    ('ideas', '站务与共建', 'ideas', '补充资料、报告问题，提出社区需要的功能。'),
)


def render():
    e = escape
    cards = []
    options = []
    for key, name, category, description in BOARDS:
        encoded = quote(category)
        browse = f'{DISCUSSIONS}/categories/{encoded}'
        post = f'{DISCUSSIONS}/new?category={encoded}'
        if key == 'stories':
            story = f'''<section class="forum-story" id="stories" aria-labelledby="story-title">
              <div><h2 id="story-title">{name}</h2><p>{description}欢迎写下一个你亲历的瞬间，也可以用昵称署名。</p>
              <p>优秀来稿可经作者同意后整理成册，也可进一步考虑出版。选编时会另行确认使用范围与署名。</p></div>
              <div class="actions"><a class="button primary" href="{post}">写下我的故事 ↗</a><a href="{browse}">读大家的故事 ↗</a></div>
            </section>'''
        else:
            cards.append(f'''<article class="forum-board">
                <div><h3><a href="{browse}">{name}</a></h3><p>{description}</p></div>
                <a class="forum-post" href="{post}" aria-label="在{name}发帖">发帖 ↗</a>
              </article>''')
        options.append(f'<option value="{key}" data-category="{e(category, quote=True)}">{name}</option>')
    names = {category: name for _, name, category, _ in BOARDS}
    names['announcements'] = '站务公告'
    snapshot = json.loads(SNAPSHOT.read_text(encoding='utf-8'))
    initial_data = json.dumps(snapshot, ensure_ascii=False, separators=(',', ':')).replace('<', r'\u003c')
    initial = []
    for item in snapshot['threads']:
        number = int(item['number'])
        label = names.get(item['category'], item['category'])
        initial.append(f'''<li>
          <a class="forum-thread-title" href="{DISCUSSIONS}/{number}">{e(item['title'])}</a>
          <small>{e(label)} · {item['replies']} 条讨论回复</small>
        </li>''')
    return f'''{story}
      <section class="forum-section" aria-labelledby="boards-heading">
        <div class="campus-section-heading"><h2 id="boards-heading">讨论分区</h2><a href="{DISCUSSIONS}">查看完整讨论区 ↗</a></div>
        <div class="forum-boards">{''.join(cards)}</div>
      </section>
      <section class="forum-section" id="recent-topics" data-forum data-feed="{FEED}" data-snapshot="/scores/community/forum-snapshot.json" aria-labelledby="recent-heading">
        <div class="campus-section-heading"><h2 id="recent-heading">最近讨论</h2><a href="{DISCUSSIONS}/new/choose">发起新话题 ↗</a></div>
        <form class="forum-filters" data-forum-filter hidden>
          <label>搜索主题<input name="q" type="search" maxlength="100" placeholder="题目、分区或发帖人"></label>
          <label>分区<select name="section"><option value="">全部分区</option>{''.join(options)}<option value="announcements" data-category="announcements">站务公告</option></select></label>
        </form>
        <p class="meta" data-forum-status aria-live="polite">打开主题即可阅读。登录 GitHub 后可以发帖、回复和关注讨论。</p>
        <ul class="forum-threads" data-forum-list>{''.join(initial)}</ul>
        <script type="application/json" data-forum-initial>{initial_data}</script>
      </section>
      <section class="forum-section" id="signature" aria-labelledby="signature-heading">
        <details class="forum-signature" data-forum-signature hidden><summary id="signature-heading">设置发帖签名</summary>
          <p>用「大学－乐器－昵称」让同好更容易认出你。签名保存在当前浏览器，可复制到帖子末尾。</p>
          <form data-signature-form>
            <label>大学<input name="school" maxlength="40" required placeholder="国科大"></label>
            <label>乐器<input name="instrument" maxlength="30" required placeholder="高音笙"></label>
            <label>昵称<input name="nickname" maxlength="30" required placeholder="泰泰"></label>
            <div class="actions"><button class="button primary" type="submit">保存签名</button>
              <button class="button" type="button" data-signature-copy disabled>复制签名</button>
              <button class="button" type="reset">清除</button></div>
            <p data-signature-preview hidden>发帖签名 <output></output></p>
            <p class="meta" data-signature-status role="status" aria-live="polite"></p>
          </form>
        </details>
      </section>'''
