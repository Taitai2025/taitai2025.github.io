"""Public references and working notes for university orchestra members."""

from html import escape


ROUTE = '/scores/guides/study/'
JIANPU = 'https://openstd.samr.gov.cn/bzgk/std/newGbInfo?hcno=82F1F2A5D29BE2ECECF4C6269F29D758'
STAFF = 'https://openstd.samr.gov.cn/bzgk/std/newGbInfo?hcno=B69E944BBA1A91A76B99D71CAAE28E81'
HKCO = 'https://www.hkco.org'


def cards(items):
    return '<div class="campus-three">'+''.join(
        f'<article><p class="meta">{escape(kind)}</p><h3>{escape(title)}</h3>'
        f'<p>{escape(description)}</p><a href="{escape(url, quote=True)}">{escape(label)} ↗</a></article>'
        for kind,title,description,url,label in items
    )+'</div>'


def build(api):
    standards = cards([
        ('现行国家推荐性标准', 'GB/T 46845-2025《音乐曲谱出版 简谱 通用规范》',
         '查简谱的出版规范。做最终印件时，可回到原文核对调号、音符与节奏、表情记号和版式。',
         JIANPU, '查看或下载官方标准'),
        ('现行国家推荐性标准', 'GB/T 46846-2025《音乐曲谱出版 五线谱 通用规范》',
         '查总谱和五线谱分谱使用的出版规范。转谱前，用它与实际谱本对照识别原始记号。',
         STAFF, '查看或下载官方标准'),
    ])
    arranging = cards([
        ('参考表 · PDF', '常规乐器音域表及总谱格式',
         '对照香港中乐团所用乐器的定弦、音域与记谱方式，分清实响和八度移调。配给本团时，再核对实际乐器制式与演奏员的常用音区。',
         HKCO+'/uploads/docs/682542db204771.pdf', '香港中乐团音域表'),
        ('课程大纲 · 2016', '从乐器法走到配器',
         '可按大纲梳理乐器特性、常见组合和伴奏写法。大纲另列《管弦乐队配器法》和民族管弦乐配器参考书。',
         'https://music.ujn.edu.cn/info/1094/2497.htm', '济南大学《配器》教学大纲'),
        ('课程教学方案', '管弦乐配器教学方案',
         '供混编乐团查阅。从乐器声学、组合与平衡，读到小型编制及管弦乐队的整体配器。',
         'https://www.sccm.edu.cn/course/orchestral/project.html', '四川音乐学院教学方案'),
        ('乐器介绍', '按声部认识中乐乐器',
         '从拉弦开始，可继续查弹拨、吹管和敲击乐器，了解不同乐器的构造与常见用法。',
         HKCO+'/tc/Instrument-Rd/Chinese-Instruments/Bowed-String-Instruments.html', '香港中乐团乐器介绍'),
        ('正式出版', '《管弦乐配器法（修订版）》',
         '戴宏威编著，中央音乐学院出版社出版。涵盖乐器法与配器法，附谱例及中外文名称对照，可供混编乐团查阅西洋乐器部分。',
         'https://press.ccom.edu.cn/info/1687/17232.htm', '出版社书目'),
        ('考试参考书目', '《民族管弦乐队配器法》',
         '朱晓谷著，苏州大学出版社 2020 年版。西安音乐学院参考书目第 13 页（印刷页 36）同时列有其《民族管弦乐队乐器法》2016 年版，可按书名与作者查找馆藏。',
         'https://zsb.xacom.edu.cn/_upload/article/files/12/f2/e079e494428099b049b27bbf8473/9d1293ad-04e5-45af-a43a-ea6514f46da4.pdf#page=13', '西安音乐学院参考书目 · 第 13 页'),
    ])
    reading = cards([
        ('公开谱源', '香港中乐团免费乐谱',
         '先选具体版本，再对照同一版本的总谱和分谱。采用、转载与再编条件请查看各份原件说明。',
         HKCO+'/tc/Community/Free-Score.html','香港中乐团免费乐谱'),
        ('乐团出版物', '香港中乐团免费书刊',
         '从乐团出版物查器乐实践、活动和中乐背景，适合配合听录音、读谱与写节目说明。',
         HKCO+'/tc/Community/Free-Publications.html','香港中乐团免费书刊'),
        ('本站', '编配案例与可操作工具',
         '先听原编制，再试着调整声部。可在本站对照编配案例，也可在编配工具里打开 MusicXML 试配。',
         '/scores/arrangements/','查看编配案例'),
    ])
    body = f'''<div class="campus-page">
      <section class="campus-banner"><div class="shell">
        <nav aria-label="面包屑"><a href="/scores/guides/">排练与谱务指南</a> / 配器与制谱资料</nav>
        <h1>配器与制谱资料</h1><p class="campus-lede">从核对乐器音域、读总谱，到制出排练时好用的分谱。</p>
        <div class="actions"><a class="button primary" href="#standards">查曲谱国标</a><a class="button" href="#arranging">查配器资料</a><a href="#rehearsal-check">看交付检查</a></div>
      </div></section>
      <section class="shell" id="standards"><h2>曲谱出版国标</h2><p>简谱和五线谱两项标准均自 2026 年 4 月 1 日起实施。由官方入口查阅全文。</p>{standards}</section>
      <section class="campus-tinted" id="arranging"><div class="shell"><h2>民族管弦乐与混编配器</h2>{arranging}</div></section>
      <section class="shell" id="rehearsal-check"><h2>从总谱到排练分谱</h2>
        <ol class="campus-steps">
          <li><strong>先核编制与音区。</strong> 记录能到场的演奏员、乐器调性、定弦和换奏安排。对照实响与记谱，把主旋律、低音、节奏骨架和关键回应放在实际能胜任的声部。</li>
          <li><strong>按原谱逐段读回。</strong> 同时核对拍子、速度、移调、重复、连线、延音线、表情及乐章边界。固定调、首调和提示旋律版本都从同一份核准的音乐内容生成。</li>
          <li><strong>按实际排练翻页。</strong> 打印一份双面样谱，找演奏员按原速翻页。优先把换页安排在原谱休止附近，将谱架上的字与符号读清后，再缩短行距或减少页数。</li>
          <li><strong>标注版本和有待确认处。</strong> 导出的分谱写明乐器、调号、记谱方式、来源版次和修改日期。发现疑问时记录到乐章、小节和声部，便于复查。</li>
        </ol>
        <div class="actions"><a class="button" href="/scores/guides/rehearsal/">查看更多排练与校谱方法</a><a class="button" href="/scores/tools/arrange/">打开 MusicXML 编配工具</a><a href="/scores/community/?section=arranging#recent-topics">讨论配器问题 →</a></div>
      </section>
      <section class="campus-tinted"><div class="shell"><h2>找谱例与读物</h2>{reading}</div></section>
    </div>'''
    api.output(ROUTE,'配器与制谱资料','简谱和五线谱国家标准、民族管弦乐配器、乐器音域与高校乐团校谱方法。',
               body,active='/scores/guides/')
