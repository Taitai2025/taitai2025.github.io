"""Render the browser-only editor for each orchestra's public contributions."""
from hashlib import sha256
from html import escape
from pathlib import Path


ASSETS=Path(__file__).resolve().parent.parent/'scores/orchestras'
ROUTE='/scores/orchestras/workbench/'


def asset(name):
    return '/scores/orchestras/'+name+'?v='+sha256((ASSETS/name).read_bytes()).hexdigest()[:12]


def build(api,records):
    options=''.join(f'<option value="{slug}" data-city="{escape(r["profile"]["city"],quote=True)}">'
                    f'{escape(r["profile"]["name"])}</option>' for slug,r in records.items())
    if not options:
        return
    intro='整理本团介绍、演出和节目资料，在浏览器生成可随邮件提交的投稿文件。核对后由站主统一发布。'
    heading=api.hero('高校乐团共建','乐团资料工作台',intro)
    body='''<section class="shell workbench" id="workbench">
  <div class="workbench-start">
    <div><h2>选择乐团</h2><p>先选本团，再补充乐团介绍或演出。</p></div>
    <label class="community-field"><span>乐团</span><select id="edit-orchestra"><option value="">选择一支乐团</option>'''+options+'''</select></label>
    <label class="community-field" id="edit-mode-label" hidden><span>编辑内容</span><select id="edit-mode"><option value="events">演出与节目</option><option value="profile">乐团介绍</option></select></label>
  </div>
  <p id="workbench-status" role="status" aria-live="polite"></p>
  <form id="profile-form" hidden>
    <fieldset>
      <legend>公开介绍</legend>
      <div class="workbench-fields">
        <label class="community-field"><span>乐团全称</span><input name="name" maxlength="240" required></label>
        <label class="community-field"><span>所属高校</span><input name="university" maxlength="240" required></label>
        <label class="community-field"><span>国家或地区</span><input name="country" maxlength="240" required></label>
        <label class="community-field"><span>所在城市</span><input name="city" maxlength="240" required></label>
      </div>
      <label class="community-field"><span>简介摘要</span><textarea name="summary" maxlength="600" rows="2" required></textarea></label>
      <label class="community-field"><span>详细介绍（段落之间空一行）</span><textarea name="intro" maxlength="28900" rows="6" required></textarea></label>
      <div class="workbench-fields">
        <label class="community-field"><span>声部（每行一个）</span><textarea name="sections" maxlength="975" rows="3"></textarea></label>
        <label class="community-field"><span>公开别名（每行一个）</span><textarea name="aliases" maxlength="1455" rows="3"></textarea></label>
      </div>
    </fieldset>
    <fieldset>
      <legend>资料来源与公开入口</legend>
      <label class="community-field"><span>资料署名</span><input name="credit" maxlength="240" required></label>
      <div class="workbench-fields">
        <label class="community-field"><span>主要来源名称</span><input name="sourceLabel" maxlength="200" required></label>
        <label class="community-field"><span>主要来源 HTTPS 链接</span><input name="sourceUrl" type="url" maxlength="2000" required></label>
        <label class="community-field"><span>官方入口名称（可选）</span><input name="officialLabel" maxlength="200"></label>
        <label class="community-field"><span>官方入口 HTTPS 链接（可选）</span><input name="officialUrl" type="url" maxlength="2000"></label>
      </div>
      <p class="workbench-hint" id="workbench-profile-sources"></p>
      <label class="workbench-check"><input name="ready" type="checkbox"> 提交审核后申请展示这份介绍</label>
    </fieldset>
    <button class="button primary" type="submit">生成本团介绍文件</button>
    <p id="workbench-profile-feedback" role="status" aria-live="polite"></p>
  </form>
  <section id="workbench-profile-result" class="workbench-result" hidden aria-labelledby="workbench-profile-title">
    <h2 id="workbench-profile-title" tabindex="-1">本团介绍文件已生成</h2>
    <p id="workbench-profile-label"></p>
    <p>下载后可随邮件发给站主。也可直接发送介绍文字与出处。</p>
    <div class="actions"><a id="workbench-profile-download" class="button primary" download="profile.json">下载 profile.json</a><a class="button" id="workbench-profile-submit" href="/scores/orchestras/submit/">查看投稿方式</a></div>
    <details><summary>查看生成的乐团介绍</summary><pre id="workbench-profile-preview"></pre></details>
  </section>
  <label class="community-field workbench-short" id="edit-existing-label" hidden><span>活动</span><select id="edit-existing"><option value="">新增一场活动</option></select></label>
  <form id="event-form" hidden>
    <fieldset>
      <legend>时间与场地</legend>
      <div class="workbench-fields">
        <label class="community-field"><span>活动名称（必填）</span><input name="title" maxlength="240" required></label>
        <label class="community-field"><span>当前状态</span><select name="status"><option value="scheduled">演出公告</option><option value="completed">活动记录</option><option value="postponed">已延期</option><option value="cancelled">已取消</option></select></label>
        <label class="community-field"><span>举办城市（必填）</span><input name="city" maxlength="240" required></label>
        <label class="community-field"><span>演出场地（必填）</span><input name="venue" maxlength="240" required></label>
        <label class="community-field"><span>准确日期</span><input name="date" type="date"></label>
        <label class="community-field"><span>日期范围（只有月份或年份时填写）</span><input name="dateLabel" maxlength="240" placeholder="如 2027 年春季"></label>
        <label class="community-field"><span>当地开演时间</span><input name="time" type="time"></label>
        <label class="community-field"><span>当地 UTC 偏移</span><input name="utcOffset" maxlength="6" placeholder="如 +08:00 或 -07:00" aria-describedby="offset-help"></label>
      </div>
      <p class="workbench-hint" id="offset-help">海外场次请填写活动当天的 UTC 偏移，注意当地夏令时。时间和时区无法核实可留空。</p>
      <label class="community-field"><span>活动说明（必填）</span><textarea name="description" maxlength="3000" rows="3" required></textarea></label>
      <div class="workbench-fields">
        <label class="community-field"><span>主要来源名称（必填）</span><input name="sourceLabel" maxlength="200" required placeholder="如 XX 大学艺术中心演出公告"></label>
        <label class="community-field"><span>原始公告 HTTPS 链接（必填）</span><input name="sourceUrl" type="url" maxlength="2000" required></label>
      </div>
    </fieldset>
    <fieldset>
      <legend>节目单</legend>
      <label class="community-field workbench-short"><span>公布情况</span><select name="programmeStatus"><option value="not-announced">未公布</option><option value="selection">已公布部分曲目</option><option value="complete">完整节目单</option></select></label>
      <div id="workbench-programme" hidden><div id="workbench-programme-rows"></div><button class="button" type="button" id="add-work">添加一首曲目</button></div>
    </fieldset>
    <fieldset>
      <legend>海报、节目单与照片</legend>
      <p class="workbench-hint" id="workbench-media-note">可添加已经公开的图片或节目单出处。获准展示的原件可以作为邮件附件发给站主。</p>
      <details id="workbench-media-fields"><summary>添加一个公开媒体链接</summary>
        <div class="workbench-fields">
          <label class="community-field"><span>类型</span><select name="mediaKind"><option value="poster">海报</option><option value="programme">节目单</option><option value="photo">演出照片</option></select></label>
          <label class="community-field"><span>图注或名称</span><input name="mediaCaption" maxlength="1000"></label>
          <label class="community-field"><span>发布机构或摄影署名</span><input name="mediaCredit" maxlength="1000"></label>
          <label class="community-field"><span>原发布方 HTTPS 链接</span><input name="mediaUrl" type="url" maxlength="2000"></label>
        </div>
      </details>
    </fieldset>
    <button class="button primary" type="submit">生成本团投稿文件</button>
    <p id="workbench-form-feedback" role="status" aria-live="polite"></p>
  </form>
  <section id="workbench-result" class="workbench-result" hidden aria-labelledby="workbench-result-title">
    <h2 id="workbench-result-title" tabindex="-1">投稿文件已生成</h2>
    <p id="workbench-result-label"></p>
    <p>下载后可随邮件提交。请注明乐团、演出日期和资料出处。</p>
    <div class="actions"><a id="workbench-events-download" class="button primary" download="events.json">下载 events.json</a><a id="workbench-media-download" class="button" download="media.json">下载 media.json</a><a class="button" id="workbench-submit" href="/scores/orchestras/submit/">查看投稿方式</a></div>
    <details><summary>查看本次生成的活动</summary><pre id="workbench-preview"></pre></details>
  </section>
  <p><a href="/scores/orchestras/contribution-guide.md">查看资料征集说明</a> · <a href="/scores/orchestras/submit/">通过邮件等方式投稿</a> · <a href="/scores/campus-events/">查看各校演出</a></p>
  <noscript><p>浏览器需要启用 JavaScript 才能整理文件。也可使用上面的维护指南或邮件入口。</p></noscript>
</section>
<template id="workbench-work-row">
  <div class="workbench-work">
    <label class="community-field"><span>曲目名称</span><input data-song="title" maxlength="200"></label>
    <label class="community-field"><span>作曲或编配</span><input data-song="composer" maxlength="500"></label>
    <label class="community-field"><span>乐章、独奏或版本</span><input data-song="note" maxlength="500"></label>
    <button class="button" type="button" data-remove-work>移除此曲</button>
  </div>
</template>'''
    api.output(ROUTE,'乐团资料工作台',intro,heading+body,active='/scores/orchestras/',
               script=asset('event-workbench.js'),styles=(asset('event-workbench.css'),))
