#!/usr/bin/env python3
"""Derive instrument labels from the published score filenames.

This is an index of observed instruments, not a score transcription. Composite
percussion assignments, doublings, optional parts and uncertain labels stay
visible so the comparison does not silently count them as complete coverage.
"""
from pathlib import Path
import json
import re

HERE = Path(__file__).resolve().parent
ALIASES = {
    "打击乐1大军鼓": "大军鼓",
    "打击乐2音束": "音束",
    "打击乐3吊镲": "吊镲",
    "打击乐4大锣": "大锣",
    "打击乐5钟琴": "钟琴",
    "打击乐6颤音琴": "颤音琴",
    "高笙": "高音笙", "中笙": "中音笙", "低笙": "低音笙",
    "高唢": "高音唢呐", "中唢": "中音唢呐", "次中音唢": "次中音唢呐",
    "低唢": "低音唢呐", "低革胡": "低音革胡",
    "筝": "古筝", "贝司": "贝斯", "中音排笙": "中音排笙",
    "吊钹": "吊镲",

    "高音木琴": "高音木琴", "F圆号": "圆号", "B♭小号": "小号",
    "B♭单簧管": "单簧管", "小打击": "小打击", "鼓": "鼓",
    "Bb调低音单簧管": "低音单簧管", "Bb调高音萨克斯": "高音萨克斯",
    "Eb调中音萨克斯": "中音萨克斯",
    "中胡独奏": "中胡", "扬琴II": "扬琴", "打击": "打击乐",
}
TRAD = str.maketrans("嗩箏鐵鈸鑼擊揚鈴鬍", "唢筝铁钹锣击扬铃胡")
AMBIGUOUS = {"Tim", "打击乐", "鼓", "小打击", "管", "琴", "合奏", "人声"}
FAMILIES = {
    "民族管乐": "笛 箫 埙 排箫 哨笛 小笛 高笛 中笛 梆笛 曲笛 大笛 新笛 长膜笛 短膜笛 笙 高音笙 中音笙 低音笙 高音键笙 中音排笙 低音抱笙 抱笙 唢呐 高音唢呐 中音唢呐 次中音唢呐 低音唢呐 巴乌 管子 葫芦丝",
    "弹拨与键盘": "扬琴 柳琴 琵琶 三弦 中阮 大阮 古筝 箜篌 竖琴 钢琴",
    "弦乐与低音": "高胡 二胡 中胡 革胡 低音革胡 小提琴 中提琴 大提琴 低音提琴 贝斯",
    "西洋管乐": "短笛 长笛 双簧管 单簧管 低音单簧管 大管 低音管 高音萨克斯 中音萨克斯 小号 圆号 长号 上低音号 大号",
    "打击乐": "打击乐 鼓 定音鼓 堂鼓 低箔 小堂鼓 大堂鼓 大鼓 中国大鼓 大军鼓 小军鼓 低音鼓 排鼓 手鼓 手鼓与小军鼓 小打击 小锣 大锣 中锣 芒锣 低锣 风锣 云锣 京锣 小铮锣 小汤锣 碰铃 铃鼓 小铃鼓 大镲 吊镲 小镲 小钹 大钹 中国钹 铙钹 钹 吊镲 小钹 颤音琴 木琴 高音木琴 铁琴 钢片琴 铝板琴 钟琴 管钟 编钟 音束 大军镲 三角铁 响板 梆子 竹板 南梆子 木鱼 沙槌 卡巴萨 音树 马铃 铃 铃圈 串钟 风铃 弹弓盒 弹响器 碎子 奶锣 大铙 唢呐",
    "声乐与其他": "声乐",
}
CATEGORY = {name: family for family, names in FAMILIES.items() for name in names.split()}
CATEGORY["唢呐"] = "民族管乐"
SCOPE_NOTES = {
    "honggaoliang": "保留所提供分谱的29个乐器（组），按原谱名称索引；编号、合并谱和打击乐分工不用于推定演奏员人数或兼奏。",
    "chiweiduiyuan-wucundaowu": "保留原总谱33个演奏声部分组；1与2、3与4等合并谱不拆分，合成低音I、II沿用原称。文件索引不推定人数或兼奏。",
    "fengnian-ji": "25个原总谱乐器分别制谱；隐藏的休止谱表已补足全曲位置，低箔名称依原谱保留。",
    "qicai-zhihe": "33个原分谱分册含筝独奏与筝两个独立分册；原谱注明钢琴可不用。七章有兼奏及打击分工变化，文件索引不等于每章到场人数。",
    "la-la-land": "当前索引覆盖简谱中的有音高声部，不能据此排除原总谱中的其他声部。",
    "siji-zuqu": "本组曲按乐章有兼奏与编制变化，逐项显示全曲文件索引中出现的乐器。",
    "taiyang-song": "本作品按乐章有打击乐分工变化，逐项显示全曲文件索引中出现的乐器。",
    "wusheng-zuqu": "五个乐章编制有变化，索引并集不能还原逐乐章所需人数。",
}

# Preserve source combined-player labels while indexing known instruments.
# The two synthetic bass labels remain explicit, without guessing their setup.
SOURCE_GROUPS = {
    "长笛1与2": (["长笛"], []),
    "双簧管1与2": (["双簧管"], []),
    "Bb调单簧管1与2": (["单簧管"], []),
    "大管1与2": (["大管"], []),
    "F调圆号1与2": (["圆号"], []),
    "F调圆号3与4": (["圆号"], []),
    "Bb调小号1-3": (["小号"], []),
    "长号1与2": (["长号"], []),
    "长号3与大号": (["长号", "大号"], []),
    "大提琴加合成低音I": (["大提琴"], ["合成低音I"]),
    "低音提琴加合成低音II": (["低音提琴"], ["合成低音II"]),
}

# BEGIN 2026-12-03 SCORE LABELS
SCOPE_NOTES.update({'liyue': '保留原总谱48个演奏声部分组。中阮与柳琴、小军鼓与大军鼓、吊镲与对镲等原合并谱不拆分；仅柳琴提示依源谱标注；合成低音I、II沿用原称。索引不推定人数或兼奏。', 'niangzijun-caolianwu': '保留原总谱30个演奏声部分组；原合并吹管声部、大提琴加合成低音I、低音提琴加合成低音II不拆分。萨克斯原谱未注明具体类型，索引保持原称，不据此推定型号或人数。'})
WORK_SOURCE_GROUPS = {'liyue': {'笛子': (['笛'], []), '长笛I': (['长笛'], []), '长笛II': (['长笛'], []), '双簧管I': (['双簧管'], []), '双簧管II': (['双簧管'], []), 'Bb及A调单簧管I': (['单簧管'], []), 'Bb及A调单簧管II': (['单簧管'], []), 'Bb调低音单簧管': (['低音单簧管'], []), 'F调圆号I_II': (['圆号'], []), 'F调圆号III_IV': (['圆号'], []), 'Bb调小号I_II': (['小号'], []), '长号I_II': (['长号'], []), '中阮与柳琴': (['中阮', '柳琴'], []), '吊镲与对镲': (['吊镲', '对镲'], []), '沙筒': (['沙筒'], []), '小军鼓与大军鼓': (['小军鼓', '大军鼓'], []), '架子鼓': (['架子鼓'], []), '电贝司': (['贝斯'], []), '独奏小提琴': (['小提琴'], []), '合成低音I': ([], ['合成低音I']), '合成低音II': ([], ['合成低音II'])}, 'niangzijun-caolianwu': {'长笛I_II': (['长笛'], []), '双簧管I_II': (['双簧管'], []), 'A调单簧管I_II': (['单簧管'], []), 'Bb调低音单簧管': (['低音单簧管'], []), '萨克斯': ([], ['萨克斯（原谱未注明类型）']), 'F调圆号I_II': (['圆号'], []), 'F调圆号III_IV': (['圆号'], []), 'Bb调小号I_II_III': (['小号'], []), '长号I_II': (['长号'], []), '大提琴加合成低音I': (['大提琴'], ['合成低音I']), '低音提琴加合成低音II': (['低音提琴'], ['合成低音II'])}}
# Display the explicitly named new percussion instruments. Existing parsing
# uses the earlier CATEGORY snapshot; only the new scoped groups use these.
for _score_instrument in ["对镲", "沙筒", "架子鼓"]:
    if _score_instrument not in FAMILIES["打击乐"].split():
        FAMILIES["打击乐"] += " " + _score_instrument
# END 2026-12-03 SCORE LABELS

# Preserve the two explicitly combined source groups in Qiaoran.
SCOPE_NOTES["qiaoran"] = "保留原总谱8个乐器（组）；柳琴1-2、琵琶1-2沿用原合组，I、II为原演奏分组，文件索引不推定人数或兼奏。"
WORK_SOURCE_GROUPS["qiaoran"] = {
    "柳琴1-2": (["柳琴"], []),
    "琵琶1-2": (["琵琶"], []),
}

# Keep Caoyuan Tiandi's ten source groups; the two guzheng staves share a part.
SCOPE_NOTES["caoyuan-tiandi"] = (
    "保留原总谱10个器乐分谱单元；古筝上下两谱表合为同一分谱。"
    "打击乐Ⅰ、Ⅱ保留源分组，换奏与摇铃等说明依谱面核对；"
    "文件索引不推定演奏员人数或可兼奏安排。"
)
WORK_SOURCE_GROUPS["caoyuan-tiandi"] = {"笛子": (["笛"], [])}


# REVIEWED 2026-12-05 shengsheng-buxi
SCOPE_NOTES.update({'shengsheng-buxi': '保留原总谱28个声部，四种简谱各含全曲与五段；分奏仍在所属声部分谱内。括号中的打击乐名称只是源声部的已知乐器提示，“等”及换奏分工请读原谱；文件索引不推定演奏员人数或可兼奏安排。'})
WORK_SOURCE_GROUPS.update({'shengsheng-buxi': {'次中音笙／低音笙': [['低音笙'], ['次中音笙（源声部原称）']], '打击乐1（大鼓／小军鼓）': [['大鼓', '小军鼓'], []], '打击乐2（三角铁等）': [['三角铁'], ['其他换奏乐器见原谱']], '打击乐3（镲等）': [[], ['镲类与其他换奏乐器（依原谱）']], '打击乐4（钟琴）': [['钟琴'], []], '打击乐5（颤音琴等）': [['颤音琴'], ['其他换奏乐器见原谱']], '打击乐6（管钟等）': [['管钟'], ['其他换奏乐器见原谱']]}})

# Spring Suite keeps movement-specific combined staves and doublings visible.
# These scoped labels avoid treating I/II as instrument names or treating a
# whole-suite table family as one player's fixed assignment.
SCOPE_NOTES["spring-suite"] = (
    "五章共107个乐章谱表分组，依章合订为34个全曲谱表族；数量不代表演奏员人数。"
    "第一笛谱表册包含第一章梆笛I、II合谱及第四章梆笛／曲笛合谱；第二笛谱表只在第二、三章独立设置。"
    "芦笙兼高音笙、大革胡与大提琴、低音革胡与低音提琴各自保留；未设谱表的章不另造休止。"
)
WORK_SOURCE_GROUPS["spring-suite"] = {
    "笛组第一谱表": (["梆笛", "小笛", "笛", "口笛", "曲笛"], []),
    "笛组第二谱表": (["曲笛", "笛", "小笛"], []),
    "梆笛 I、II": (["梆笛"], []),
    "小笛／梆笛": (["小笛", "梆笛"], []),
    "小笛／曲笛": (["小笛", "曲笛"], []),
    "竹笛 I（兼口笛）": (["笛", "口笛"], []),
    "竹笛 II（兼小笛）": (["笛", "小笛"], []),
    "梆笛／曲笛": (["梆笛", "曲笛"], []),
    "新笛 I、II": (["新笛"], []),
    "新笛I／II": (["新笛"], []),
    "芦笙（兼高音笙）": (["芦笙", "高音笙"], []),
    "大三弦": (["三弦"], []),
    "吊镲／双钹": (["吊镲", "双钹"], []),
    "吊镲兼双钹": (["吊镲", "双钹"], []),
    "铃鼓／色巴依": (["铃鼓", "色巴依"], []),
    "手鼓（兼大军鼓、双钹）": (["手鼓", "大军鼓", "双钹"], []),
    "排鼓兼小军鼓": (["排鼓", "小军鼓"], []),
    "方响": (["方响"], []),
    "大革胡": (["革胡"], []),
}
# Search labels do not add required instruments or change canonical checkbox
# values. Source spellings remain visible even when a scoped row uses a family.
INSTRUMENT_SEARCH_ALIASES = {
    "革胡": ["大革胡"],
    "三弦": ["大三弦"],
    "笛": ["竹笛"],
}
for _family, _names in {
    "民族管乐": ["口笛", "芦笙"],
    "打击乐": ["双钹", "色巴依", "方响"],
}.items():
    for _name in _names:
        if _name not in FAMILIES[_family].split():
            FAMILIES[_family] += " " + _name

# REVIEWED 2026-12-05 aomen-suixiangqu
SCOPE_NOTES.update({'aomen-suixiangqu': '保留原总谱26个声部，四种简谱均含全曲与五段；竖琴左右手、弦乐分奏仍在所属分谱内。打击乐编号沿用源总谱，文件索引不推定演奏员人数或可兼奏安排。'})
WORK_SOURCE_GROUPS.update({'aomen-suixiangqu': {'Timpani': [['定音鼓'], []], 'Violoncello': [['大提琴'], []], 'Double Bass': [['低音提琴'], []], '打击乐2': [['钟琴', '低音鼓'], []], '打击乐3': [['颤音琴'], ['Congas、Tam-tam（原谱乐器名，换奏见谱）']], '打击乐4': [['小军鼓'], ['Bongos（原谱乐器名）']], '打击乐5': [['铃鼓'], ['Wood Blocks（原谱乐器名）']], '打击乐6': [['管钟', '大镲', '三角铁'], ['Cymbals（第150小节原称，具体换奏依原谱）']]}})

# BEGIN TAIWAN SPRING SOURCE LABELS
SCOPE_NOTES.update({'taiwan-zhuixiangqu': '保留原总谱22个声部分组，各组均有四版全曲简谱。键盘与打击乐的实际换器名称、谱位及反复加入提示见分谱；未注明的器种不据原声部名猜定。文件索引不等于实际到场人数。', 'chunjie-xuqu': '25个演奏声部分册各有四版，共100份；另附原唢呐合谱与锣兼奏合谱各四版参考，共108份PDF。两个原合谱仅供核对，不另计演奏席位。单音合写的唢呐分配逐项见校勘方案；锣、大钹、大锣按原换器名称分别抽取。'})
WORK_SOURCE_GROUPS.update({'taiwan-zhuixiangqu': {'高笛': (['高笛'], []), '中笛': (['中笛'], []), '高笙': (['高音笙'], []), '中笙': (['中音笙'], []), '低笙': (['低音笙'], []), '嗩吶': (['唢呐'], []), '中嗩': (['中音唢呐'], []), '揚琴': (['扬琴'], []), 'cello': (['大提琴'], []), 'bass': ([], ['低音声部（原标 bass）']), '鍵盤': ([], ['键盘（原声部名称，具体器种及换器见谱）']), '擊樂': ([], ['击乐（原声部分组，具体谱位及器种见谱）'])}, 'chunjie-xuqu': {'唢呐': (['唢呐'], []), '中音唢呐': (['中音唢呐'], []), '低音喉管': (['低音喉管'], []), '锣': (['锣'], []), '水镲': (['水镲'], [])}})
for _family, _names in {'民族管乐': ['低音喉管'], '打击乐': ['锣', '水镲']}.items():
    for _name in _names:
        if _name not in FAMILIES[_family].split():
            FAMILIES[_family] += ' ' + _name
        CATEGORY[_name] = _family
# END TAIWAN SPRING SOURCE LABELS

# BEGIN LONGWU SOURCE LABELS
SCOPE_NOTES["long-wu"] = '保留原总谱27个分谱单元，各有四版全曲简谱。打击乐换器按源谱列明；通通鼓、壳铃沿用原名，鼓框／鼓边与击鼓槌为奏法。小堂鼓谱中的小鼓齐奏仍属该分谱。文件索引不推定演奏员人数或可兼奏安排。'
WORK_SOURCE_GROUPS["long-wu"] = {'中国大鼓': (['中国大鼓', '吊镲', '高音梆子'], []), '拍板': (['拍板', '小木鱼', '高音梆子', '弹簧板'], []), '小堂鼓': (['小堂鼓', '壳铃', '小鼓'], []), '排鼓': (['排鼓', '大吊钹', '高音梆子', '军镲'], []), '通通鼓': (['通通鼓', '吊镲', '中音梆子', '京铙钹'], []), '花盆鼓': (['花盆鼓', '铃鼓', '中音梆子', '京大锣（高音）'], []), '小军鼓': (['小军鼓', '小木鱼', '京小锣'], [])}
for _name in ['中国大鼓', '中音梆子', '京大锣（高音）', '京小锣', '京铙钹', '军镲', '吊镲', '壳铃', '大吊钹', '小军鼓', '小堂鼓', '小木鱼', '小鼓', '弹簧板', '拍板', '排鼓', '花盆鼓', '通通鼓', '铃鼓', '高音梆子']:
    if _name not in FAMILIES["打击乐"].split():
        FAMILIES["打击乐"] += " " + _name
# END LONGWU SOURCE LABELS

# BEGIN EAGLE ZENG REVIEWED SOURCE LABELS
SCOPE_NOTES["ying-tuteng"] = "保留原总谱12个声部；高胡I/II、二胡I—IV、中胡I/II独立成谱，中阮、大阮及打击乐I/II依原分工。打击乐的具体换器见谱面；文件索引不推定人数或兼奏。"
WORK_SOURCE_GROUPS["ying-tuteng"] = {
    "高胡I": (["高胡"], []), "高胡II": (["高胡"], []),
    "二胡I": (["二胡"], []), "二胡II": (["二胡"], []),
    "二胡III": (["二胡"], []), "二胡IV": (["二胡"], []),
    "中胡I": (["中胡"], []), "中胡II": (["中胡"], []),
    "打击乐I": (["中国大鼓", "吊镲", "小锣", "钢片琴"], []),
    "打击乐II": (["木鱼", "排鼓", "吊镲", "颤音琴"], []),
}
SCOPE_NOTES["zenghouyi-chuanqi"] = "采用二胡与钢琴版；两件乐器各有四种简谱，另附两种钢琴五线分谱。十个PDF是谱式版本数，实际原谱乐器为二胡、钢琴。"
# END EAGLE ZENG REVIEWED SOURCE LABELS

def window_json(path):
    text = path.read_text(encoding="utf-8")
    return json.loads(text.split(" = ", 1)[1].strip().removesuffix(";"))


RECOVERED_SCORE_SLUGS = {
    "ji-shaonian", "zai-na-yao-yuan-de-di-fang", "de-yin",
    "yao-zu-wu-qu", "wang-chun-feng",
}
SCOPE_NOTES.update({
    "zai-na-yao-yuan-de-di-fang": "依原总谱保留25个器乐分谱单元；原合谱的高、中音唢呐及大三弦、大阮分别提取，I、II合组和打击乐兼奏仍依原谱。四乐章版本沿用整曲小节号，文件索引不推定演奏员人数。",
    "de-yin": "保留原六重奏的6个器乐分谱单元；二胡（兼中胡）按原谱换奏，扬琴的双谱表仍属于同一分谱，不计为两位演奏员。",
    "yao-zu-wu-qu": "依1979年第三稿提取23个器乐分谱单元；短膜笛、长膜笛分别制谱，大胡、低胡及低音喉管保留原称，不擅自替换为现代乐器名称。",
    "wang-chun-feng": "保留26个器乐分谱单元；中音唢呐与次中音唢呐从原共用谱表分别提取。异节奏分行表示同一乐器的声部，不推定演奏员人数。",
})
WORK_SOURCE_GROUPS.update({
    "zai-na-yao-yuan-de-di-fang": {
        "梆笛 I、II": (["梆笛"], []),
        "曲笛 I、II": (["曲笛"], []),
        "新笛 I、II": (["新笛"], []),
        "高音唢呐 I、II": (["高音唢呐"], []),
        "大三弦": (["大三弦"], []),
        "大革胡": (["大革胡"], []),
        "方响兼木琴": (["方响", "木琴"], []),
        "大镲／椰子／三角铁": (["大镲", "椰子", "三角铁"], []),
    },
    "de-yin": {"笛子": (["笛"], [])},
    "yao-zu-wu-qu": {
        "低音喉管": (["低音喉管"], []),
        "大胡": (["大胡"], []),
        "低胡": (["低胡"], []),
    },
    "wang-chun-feng": {"低音喉管": (["低音喉管"], [])},
})
# These source names remain distinct; only the explicitly scoped groups above
# use them, so existing work parsing is unchanged.
for _family, _names in {
    "民族管乐": ["低音喉管"],
    "弹拨与键盘": ["大三弦"],
    "弦乐与低音": ["大革胡", "大胡", "低胡"],
    "打击乐": ["方响", "椰子"],
}.items():
    for _name in _names:
        if _name not in FAMILIES[_family].split():
            FAMILIES[_family] += " " + _name


SCOPE_NOTES["jiangjun-ling-limo"] = (
    "保留李墨2018版总谱的10个器乐分谱单元；筝上下两谱表合为一份，二胡Ⅰ、Ⅱ分别保留。"
    "打击乐分谱包含大鼓、碰铃、大镲、木鱼，换奏依谱面标注；文件索引不推定演奏员人数。"
)
WORK_SOURCE_GROUPS["jiangjun-ling-limo"] = {
    "打击乐": (["大鼓", "碰铃", "大镲", "木鱼"], []),
}


# Preserve the source combined groups of Festival Overture.
SCOPE_NOTES["jieri-xuqu"] = (
    "保留原总谱23个器乐分谱单元、24条谱表；钢琴上下谱表合为同一分谱。"
    "唢呐合组及打击乐换奏依原谱保留，索引不推定演奏员人数或兼奏安排。"
)
WORK_SOURCE_GROUPS["jieri-xuqu"] = {
    "中音唢呐／次中音唢呐": (["中音唢呐", "次中音唢呐", "低音唢呐"], []),
    "双镲／吊镲": (["双镲", "吊镲"], []),
    "小鼓／小镲": (["小鼓", "小镲"], []),
}
# Keep the explicitly named percussion labels without changing old parsing.
for _name in ["双镲", "小鼓"]:
    if _name not in FAMILIES["打击乐"].split():
        FAMILIES["打击乐"] += " " + _name


# These release filenames prefix the unchanged source voice with the title.
WORK_FILE_TITLE_PREFIXES = {"zhushi": "竹石_", "chama-xuanduan": "茶马（选段）_"}
WORK_FILE_TITLE_PREFIXES.update({
    "mengwu-dunhuang": "梦舞敦煌_",
})
WORK_SOURCE_GROUPS.update({
    "mengwu-dunhuang": {"笛子": (["笛"], [])},
    "zhushi": {"竹笛": (["笛"], [])},
    "chama-xuanduan": {"竹笛": (["笛"], []), "板胡独奏": (["板胡"], [])},
})
if "板胡" not in FAMILIES["弦乐与低音"].split():
    FAMILIES["弦乐与低音"] += " 板胡"


# AWA / CARMEN SOURCE LABELS
# These scoped mappings describe file groups, not a performer headcount.
SCOPE_NOTES["awashan"] = (
    "依据34页正式总谱保留133小节、30个器乐分谱单元；高音笙I／II、扬琴I／II仍为联合分谱。"
    "打击I—VII保留原分工，具体乐器与换奏见谱；低音管按民族管乐标示，原名不变。"
    "文件索引不推定演奏员人数或兼奏安排。"
)
SCOPE_NOTES["carmen-suite-peng-xiuwen"] = (
    "比才作曲、彭修文改编；四章共89个乐章分谱单元，归为27个全曲分谱单元。"
    "中音、次中音唢呐及第四章的大钹、铃鼓按复核声部分开；原联合谱表分工见校勘说明。"
    "大马头琴、低音马头琴保留原称；未配器的乐章不另造休止谱。文件索引不代表到场人数。"
)
WORK_SOURCE_GROUPS["awashan"] = {'梆笛 I（兼小笛）': (['梆笛', '小笛'], []),
 '曲笛 II': (['曲笛'], []),
 '大笛 I': (['大笛'], []),
 '大笛 II（兼洞箫）': (['大笛', '洞箫'], []),
 '加键高音唢呐': (['加键高音唢呐'], []),
 '加键中音唢呐': (['加键中音唢呐'], []),
 '加键次中音唢呐': (['加键次中音唢呐'], []),
 '加键低音唢呐': (['加键低音唢呐'], []),
 '高音笙 I／II（联合分谱）': (['高音笙'], []),
 '中音笙': (['中音笙'], []),
 '低音笙': (['低音笙'], []),
 '中音管': (['中音管'], []),
 '低音管': (['低音管（民族管乐）'], []),
 '柳琴': (['柳琴'], []),
 '琵琶': (['琵琶'], []),
 '扬琴 I／II': (['扬琴'], []),
 '三弦': (['三弦'], []),
 '中阮': (['中阮'], []),
 '高胡／板胡': (['高胡', '板胡'], []),
 '二胡': (['二胡'], []),
 '中胡': (['中胡'], []),
 '大提琴': (['大提琴'], []),
 '低音提琴': (['低音提琴'], []),
 '打击 I': ([], ['原打击 I 分工；具体乐器及换奏见分谱']),
 '打击 II': ([], ['原打击 II 分工；具体乐器及换奏见分谱']),
 '打击 III': ([], ['原打击 III 分工；具体乐器及换奏见分谱']),
 '打击 IV': ([], ['原打击 IV 分工；具体乐器及换奏见分谱']),
 '打击 V': ([], ['原打击 V 分工；具体乐器及换奏见分谱']),
 '打击 VI': ([], ['原打击 VI 分工；具体乐器及换奏见分谱']),
 '打击 VII': ([], ['原打击 VII 分工；具体乐器及换奏见分谱'])}
WORK_SOURCE_GROUPS["carmen-suite-peng-xiuwen"] = {'短膜笛／长膜笛Ⅰ': (['短膜笛', '长膜笛'], []),
 '短膜笛': (['短膜笛'], []),
 '长膜笛 I（兼短膜笛）': (['短膜笛', '长膜笛'], []),
 '长膜笛': (['长膜笛'], []),
 '长膜笛（降E）': (['长膜笛'], []),
 '长膜笛 II': (['长膜笛'], []),
 '新笛': (['新笛'], []),
 '高音笙': (['高音笙'], []),
 '中音笙': (['中音笙'], []),
 '唢呐': (['唢呐'], []),
 '中音唢呐': (['中音唢呐'], []),
 '次中音唢呐': (['次中音唢呐'], []),
 '低音唢呐': (['低音唢呐'], []),
 '低音喉管': (['低音喉管'], []),
 '扬琴': (['扬琴'], []),
 '柳琴': (['柳琴'], []),
 '琵琶': (['琵琶'], []),
 '中阮': (['中阮'], []),
 '三弦': (['三弦'], []),
 '大阮': (['大阮'], []),
 '筝': (['古筝'], []),
 '三角铁': (['三角铁'], []),
 '大钹（兼铃）': (['大钹', '铃'], []),
 '大钹': (['大钹'], []),
 '响板': (['响板'], []),
 '铃鼓': (['铃鼓'], []),
 '定音鼓': (['定音鼓'], []),
 '高胡': (['高胡'], []),
 '二胡': (['二胡'], []),
 '中胡': (['中胡'], []),
 '大马头琴': (['大马头琴'], []),
 '低音马头琴': (['低音马头琴'], [])}
# Do not change the generic CATEGORY snapshot used by existing works.
# The qualified bass guan value avoids colliding with the existing Western
# "低音管" checkbox; the actual source label remains visible as "低音管".
for _family, _names in {
    "民族管乐": ["洞箫", "加键高音唢呐", "加键中音唢呐", "加键次中音唢呐", "加键低音唢呐", "中音管", "低音管（民族管乐）"],
    "弦乐与低音": ["大马头琴", "低音马头琴"],
}.items():
    for _name in _names:
        if _name not in FAMILIES[_family].split():
            FAMILIES[_family] += " " + _name
# END AWA / CARMEN SOURCE LABELS


# HUANQING ACCEPTED SOURCE LABELS
SCOPE_NOTES["huanqing-xuqu"] = "保留原总谱19个器乐分谱单元、21条谱表；高音笙与扬琴多谱表及原分奏仍属同一分谱。打击乐合组与换奏依谱面保留，文件索引不推定演奏员人数。"
WORK_SOURCE_GROUPS["huanqing-xuqu"] = {
    "排鼓、木鱼": (["排鼓", "木鱼"], []),
    "吊钹、三角铁": (["吊镲", "三角铁"], []),
}
# END HUANQING ACCEPTED SOURCE LABELS

# CAIYUN ZHUIYUE SOURCE LABELS
WORK_FILE_TITLE_PREFIXES["caiyun-zhuiyue"] = "彩云追月_"
SCOPE_NOTES["caiyun-zhuiyue"] = (
    "保留彭修文1996年第二稿的原编制名称；原木鱼谱表拆为小木鱼、大木鱼两份，共19个器乐分谱单元。"
    "大马头琴、低音马头琴和低音喉管沿用原称；四种简谱均为连续全曲。"
    "文件索引不推定演奏员人数或兼奏安排。"
)
WORK_SOURCE_GROUPS["caiyun-zhuiyue"] = {'短膜笛': (['短膜笛'], []), '长膜笛': (['长膜笛'], []), '新笛': (['新笛'], []), '高音笙': (['高音笙'], []), '中音笙': (['中音笙'], []), '低音喉管': (['低音喉管'], []), '扬琴': (['扬琴'], []), '柳琴': (['柳琴'], []), '琵琶': (['琵琶'], []), '中阮': (['中阮'], []), '大阮': (['大阮'], []), '吊钹': (['吊镲'], []), '小木鱼': (['小木鱼'], []), '大木鱼': (['大木鱼'], []), '高胡': (['高胡'], []), '二胡': (['二胡'], []), '中胡': (['中胡'], []), '大马头琴': (['大马头琴'], []), '低音马头琴': (['低音马头琴'], [])}
# Keep the two source percussion labels distinct without changing old parsing.
for _name in ["小木鱼", "大木鱼"]:
    if _name not in FAMILIES["打击乐"].split():
        FAMILIES["打击乐"] += " " + _name
# END CAIYUN ZHUIYUE SOURCE LABELS


# The Dachao edition keeps stable file IDs before the source instrument label.
# Strip an ID only when both the ID and its reviewed Chinese label match.
DACHAO_FILE_LABELS = {
    "bangdi": "梆笛", "qudi": "曲笛", "xindi": "新笛",
    "sheng_high": "高音笙", "sheng_alto": "中音笙", "sheng_bass": "低音笙",
    "suona_high": "高音唢呐", "suona_alto": "中音唢呐", "suona_bass": "低音唢呐",
    "liuqin": "柳琴", "pipa": "琵琶", "yangqin": "扬琴",
    "ruan_mid": "中阮", "ruan_bass": "大阮", "timpani": "定音鼓",
    "cymbal_tree_drum": "吊镲、音树、花盆鼓", "paigu": "排鼓", "toms": "通通鼓",
    "flower_snare_cymbal": "花盆鼓、小军鼓、对镲",
    "datanggu": "大堂鼓", "bass_drum": "大军鼓", "celesta": "钢片琴",
    "vibraphone": "颤音琴", "tubular_bells": "管钟", "harp": "竖琴",
    "gaohu": "高胡", "erhu": "二胡", "zhonghu": "中胡",
    "cello": "大提琴", "bass": "低音提琴",
}
SCOPE_NOTES["dachao"] = (
    "保留原总谱30个分谱声部，竖琴上下两谱表合为同一分谱。"
    "复合打击乐依原谱保留乐器名称与换奏，文件索引不推定演奏员人数或兼奏安排。"
)
WORK_SOURCE_GROUPS["dachao"] = {
    "吊镲、音树、花盆鼓": (["吊镲", "音树", "花盆鼓"], []),
    "花盆鼓、小军鼓、对镲": (["花盆鼓", "小军鼓", "对镲"], []),
    "通通鼓": (["通通鼓"], []),
}
# Extend display choices only; the generic CATEGORY parser remains unchanged.
for _name in ["花盆鼓", "通通鼓"]:
    if _name not in FAMILIES["打击乐"].split():
        FAMILIES["打击乐"] += " " + _name

# Qiaojia: stable source-part identities do not imply performer headcounts.
SCOPE_NOTES["qiaojia-dayuan"] = (
    "六章共151个乐章分谱单元，按35个稳定声部ID编全曲册；数量不代表演奏员人数。"
    "独唱／独奏声部中的人声、晋胡及替奏依原谱分段标明；合唱保持独立声部。"
    "缺席乐章在全曲索引中明示，不另造休止；兼奏及打击分工请按具体谱面安排。"
)
WORK_SOURCE_GROUPS["qiaojia-dayuan"] = {
    "高音阮": (["高音阮"], []),
    "小鼓": (["小鼓"], []), "串铃": (["串铃"], []), "镲": (["镲"], []),
    "独唱／独奏": (["声乐"], ["独奏及替奏依原谱分段标注"]),
    "合唱": (["声乐"], []), "二胡独奏": (["二胡"], []),
}
for _qiao_name, _qiao_family in [
    ("高音阮", "弹拨与键盘"), ("小鼓", "打击乐"),
    ("串铃", "打击乐"), ("镲", "打击乐"),
]:
    if _qiao_name not in FAMILIES[_qiao_family].split():
        FAMILIES[_qiao_family] += " " + _qiao_name
# Keep the generic CATEGORY snapshot used by other works unchanged. Qiaojia's
# four new labels are resolved only by its WORK_SOURCE_GROUPS mapping above.


# JIUGE SOURCE LABELS
WORK_FILE_TITLE_PREFIXES["jiuge"] = "酒歌_"
SCOPE_NOTES["jiuge"] = (
    "保留原总谱24个声部组；古筝上下谱表合为同一份分谱，四个复合打击组沿用原分组与原称。"
    "高笙及唢呐的高、中、低分组按原名索引，打击层位与逐音音色不另作推定。"
    "所有分谱均为连续211小节；文件索引不推定演奏员人数或可兼奏安排。"
)
WORK_SOURCE_GROUPS["jiuge"] = {'梆笛': (['梆笛'], []), '曲笛': (['曲笛'], []), '新笛': (['新笛'], []), '高笙': (['高音笙'], []), '中笙': (['中音笙'], []), '低笙': (['低音笙'], []), '高唢呐': (['高音唢呐'], []), '中唢呐': (['中音唢呐'], []), '低唢呐': (['低音唢呐'], []), '柳琴': (['柳琴'], []), '琵琶': (['琵琶'], []), '扬琴': (['扬琴'], []), '中阮': (['中阮'], []), '大阮': (['大阮'], []), '古筝': (['古筝'], []), '小鼓／大鼓': (['小鼓', '大鼓'], []), '吊钹／小钹／大钹': (['吊镲', '小钹', '大钹'], []), '沙球／拍板／碰铃': (['沙球', '拍板', '碰铃'], []), '奶罐／木鱼': (['奶罐', '木鱼'], []), '高胡': (['高胡'], []), '二胡': (['二胡'], []), '中胡': (['中胡'], []), '大提琴': (['大提琴'], []), '低音提琴': (['低音提琴'], [])}
for _jiuge_instrument in ["小鼓", "沙球", "拍板", "奶罐"]:
    if _jiuge_instrument not in FAMILIES["打击乐"].split():
        FAMILIES["打击乐"] += " " + _jiuge_instrument
# END JIUGE SOURCE LABELS


# BEGIN HOPE FUTURE SOURCE ROSTER
SCOPE_NOTES['hope-future'] = '保留原总谱28个分谱声部与打击乐Ⅰ—Ⅷ分工；箜篌为双谱表，扬琴沿用原合并标注。六个标题段连续演奏，文件索引不推定演奏员人数或兼奏安排。'
WORK_SOURCE_GROUPS['hope-future'] = {
    '打击乐Ⅰ': (['定音鼓'], []),
    '打击乐Ⅱ': (['大军鼓', '大鼓'], []),
    '打击乐Ⅲ': (['邦戈鼓', '桶鼓'], []),
    '打击乐Ⅳ': (['小军鼓'], []),
    '打击乐Ⅴ': (['排鼓', '管钟'], []),
    '打击乐Ⅵ': (['椰子', '吊镲', '木鱼', '云锣'], []),
    '打击乐Ⅶ': (['颤音琴', '响板', '大钹'], []),
    '打击乐Ⅷ': (['钟琴', '木琴', '吊镲', '大锣'], []),
}
for _name in ('邦戈鼓', '桶鼓', '椰子'):
    if _name not in FAMILIES['打击乐'].split():
        FAMILIES['打击乐'] += ' ' + _name
    CATEGORY[_name] = '打击乐'
# END HOPE FUTURE SOURCE ROSTER

# BEGIN LONGYUE SOURCE LABELS
SCOPE_NOTES["longyue-dongfang"] = (
    "保留原总谱29个声部、31个物理谱表；马林巴和箜篌双手各合为同一分谱。"
    "打击乐Ⅰ—Ⅷ按原分工及换奏索引，文件索引不推定演奏员人数或可兼奏安排。"
)
WORK_SOURCE_GROUPS["longyue-dongfang"] = {
    "打击乐Ⅱ": (["邦戈鼓", "通通鼓"], []),
    "打击乐Ⅲ": (["排鼓"], []),
    "打击乐Ⅳ": (["吊镲", "木鱼", "云锣"], []),
    "打击乐Ⅴ": (["大军鼓", "钟琴"], []),
    "打击乐Ⅵ": (["小军鼓", "编钟"], []),
    "打击乐Ⅶ": (["小钹", "碰钟", "大钹"], []),
    "打击乐Ⅷ": (["小锣", "颤音琴", "大锣"], []),
    "马林巴": (["马林巴"], []),
}
# The new values are used only by the scoped groups above, preserving old parsing.
for _name in ("邦戈鼓", "通通鼓", "碰钟", "马林巴"):
    if _name not in FAMILIES["打击乐"].split():
        FAMILIES["打击乐"] += " " + _name
# END LONGYUE SOURCE LABELS


# DIANXI III ACCEPTED SOURCE LABELS
SCOPE_NOTES['dianxi-tufeng-iii'] = '保留第三首30个器乐分谱单元；笙分奏与扬琴多谱表仍属于各自分谱，换奏依原谱。未提供完整音色图例的打击乐保留谱位身份，不猜具体器种或演奏法；文件索引不推定演奏员人数。'
WORK_SOURCE_GROUPS['dianxi-tufeng-iii'] = {'梆笛Ⅰ': [['梆笛'], []], '梆笛Ⅱ': [['梆笛'], []], '曲笛Ⅰ': [['曲笛'], []], '曲笛Ⅱ': [['曲笛'], []], '加键次中音唢呐': [['加键次中音唢呐'], []], '加键低音唢呐': [['加键低音唢呐'], []], '高音管（兼传统中音唢呐）': [['高音管', '中音唢呐'], []], '中音管（兼加键次中音唢呐）': [['中音管', '加键次中音唢呐'], []], '低音管（兼加键低音唢呐）': [['低音管（民族管乐）', '加键低音唢呐'], []], '高胡／板胡': [['高胡', '板胡'], []], '打击乐Ⅰ（沙锤／锣／花盆鼓）': [['沙槌', '锣', '花盆鼓'], ['保留原谱未注音色的独立谱位，完整换奏见谱']], '打击乐Ⅱ（芒锣／木琴／中国大鼓）': [['芒锣', '木琴', '中国大鼓'], ['保留原谱未注音色的独立谱位，完整换奏见谱']], '打击乐Ⅲ（芒锣／马林巴／牛铃）': [['芒锣', '马林巴', '牛铃'], ['保留原谱未注音色的独立谱位，完整换奏见谱']], '打击乐Ⅳ（串铃／吊钹／大军鼓）': [['串铃', '吊镲', '大军鼓'], ['保留原谱未注音色的独立谱位，完整换奏见谱']]}
for _family, _names in {'民族管乐': ['高音管'], '弦乐与低音': ['板胡'], '打击乐': ['花盆鼓', '马林巴', '牛铃', '串铃']}.items():
    for _name in _names:
        if _name not in FAMILIES[_family].split():
            FAMILIES[_family] += " " + _name
# END DIANXI III ACCEPTED SOURCE LABELS

# Sizhu: preserve the 27 original combined part groups.
SCOPE_NOTES['sizhu-jiaoxiang'] = '两乐章保留27个原谱声部组和28条总谱谱表。简谱文件名采用全曲声部组名称；各乐章实际器种与换奏依谱。大阮／三弦为原同组换奏，打击乐清单是两乐章并集；合组编号不等于到场人数。'
WORK_SOURCE_GROUPS['sizhu-jiaoxiang'] = {'梆笛': (['梆笛'], []), '曲笛1–2': (['曲笛'], []), '新笛1–2': (['新笛'], []), '高音笙1–3': (['高音笙'], []), '中音笙1–2': (['中音笙'], []), '低音笙1': (['低音笙'], []), '高音唢呐1–3': (['高音唢呐'], []), '中音唢呐1–2': (['中音唢呐'], []), '低音唢呐1': (['低音唢呐'], []), '定音鼓': (['定音鼓'], []), '打击乐2（大军鼓）': (['大军鼓'], []), '打击乐3（五排鼓／管钟）': (['排鼓', '管钟'], []), '打击乐4（小军鼓）': (['小军鼓'], []), '打击乐5（五木鱼／钟琴／云锣／大钹）': (['木鱼', '钟琴', '云锣', '大钹'], []), '打击乐6（吊钹／三角铁／颤音琴／响板／大钹）': (['吊镲', '三角铁', '颤音琴', '响板', '大钹'], []), '打击乐7（木琴／钟琴／管钟／大锣／颤音琴）': (['木琴', '钟琴', '管钟', '大锣', '颤音琴'], []), '柳琴1–2': (['柳琴'], []), '琵琶': (['琵琶'], []), '扬琴': (['扬琴'], []), '中阮': (['中阮'], []), '大阮／三弦': (['大阮', '三弦'], []), '竖琴': (['竖琴'], []), '高胡': (['高胡'], []), '二胡': (['二胡'], []), '中胡': (['中胡'], []), '大提琴': (['大提琴'], []), '低音提琴': (['低音提琴'], [])}

# Chou Kong Shan: keep the 26 source part units and their explicit doublings.
SCOPE_NOTES["chou-kong-shan"] = (
    "保留原总谱26个分谱单位与三个乐章的换奏；古筝Ⅰ、Ⅱ及正文板胡各自成谱。"
    "打击乐Ⅰ、Ⅱ按原声部分工，清单为全曲已辨识器种；第326小节未清器名依校注。"
    "分谱文件数不代表演奏员人数，文件索引不推定可兼奏安排。"
)
WORK_SOURCE_GROUPS["chou-kong-shan"] = {
    "梆笛Ⅰ／15管排箫": (["梆笛", "排箫"], []),
    "梆笛Ⅱ／24管排箫": (["梆笛", "排箫"], []),
    "海笛／传统高音唢呐": (["海笛", "高音唢呐"], []),
    "加键高音唢呐／加键中音唢呐": (["加键高音唢呐", "加键中音唢呐"], []),
    "加键次中音唢呐": (["加键次中音唢呐"], []),
    "管子": (["管子"], []),
    "高音笙Ⅰ": (["高音笙"], []),
    "高音笙Ⅱ": (["高音笙"], []),
    "中音笙": (["中音笙"], []),
    "柳琴": (["柳琴"], []),
    "琵琶": (["琵琶"], []),
    "扬琴": (["扬琴"], []),
    "古筝Ⅰ": (["古筝"], []),
    "古筝Ⅱ": (["古筝"], []),
    "中阮": (["中阮"], []),
    "定音鼓": (["定音鼓"], []),
    "颤音琴／排鼓／管钟": (["颤音琴", "排鼓", "管钟"], []),
    "打击乐Ⅰ": (["三角铁", "大锣", "铃鼓", "铓锣", "大齐钹", "中国大鼓", "南梆子", "大镲", "小镲"],
                  ["第326小节器名字形按源保留，具体器具须结合校注确认"]),
    "打击乐Ⅱ": (["大锣", "花盆鼓", "大镲", "小军鼓", "象脚鼓", "大军鼓", "大堂鼓", "小镲", "低音堂鼓", "铙钹", "川钹", "音树"], []),
    "竹笛独奏": (["笛"], []),
    "板胡": (["板胡"], []),
    "高胡": (["高胡"], []),
    "二胡": (["二胡"], []),
    "中胡": (["中胡"], []),
    "大提琴": (["大提琴"], []),
    "低音提琴": (["低音提琴"], []),
}
# Only these scoped groups use the appended values; earlier parsing is unchanged.
for _family, _names in {
    "民族管乐": ["海笛", "加键高音唢呐", "加键中音唢呐", "加键次中音唢呐"],
    "弦乐与低音": ["板胡"],
    "打击乐": ["铓锣", "大齐钹", "花盆鼓", "象脚鼓", "低音堂鼓", "川钹"],
}.items():
    for _name in _names:
        if _name not in FAMILIES[_family].split():
            FAMILIES[_family] += " " + _name

# Preserve the source groups and version prefix of the two restored editions.
WORK_FILE_TITLE_PREFIXES.update({
    "shahai-yijing": "沙海艺境_",
    "xiange-yin-piano": "弦歌吟_钢琴版_",
})
WORK_SOURCE_GROUPS["shahai-yijing"] = {
    "笛箫": (["笛", "箫"], []),
    "琵琶": (["琵琶"], []),
    "筝": (["古筝"], []),
    "大阮": (["大阮"], []),
    "二胡": (["二胡"], []),
    "中胡": (["中胡"], []),
    "打击乐Ⅰ": (["手鼓", "音树"], []),
    "打击乐Ⅱ": (["碰铃", "大锣", "吊镲", "三角铁", "木鱼", "邦戈鼓"], []),
}
SCOPE_NOTES["shahai-yijing"] = (
    "按原谱保留八个声部分组；笛子兼箫为同一声部，筝双谱表仍属同一分谱。"
    "六件有音高乐器各有固定调／首调与带／不带提示四版简谱；两组打击谱本体无定音高，"
    "模式名称只对应配套，带提示版使用书写音高五线提示。手鼓与音树、打击乐Ⅱ各器种的换奏依谱；"
    "15种已见器种不等于演奏人数，文件索引不推定兼奏安排。"
)
SCOPE_NOTES["xiange-yin-piano"] = (
    "采用二胡与钢琴版，保留两件乐器各四种读谱版本；钢琴上下谱表和各独立声部在同一分册内。"
    "八份PDF是读谱版本数，原编制仍为二胡与钢琴；不与乐队版混排。"
)



# Preserve this edition's original combined parts and written transpositions.
SCOPE_NOTES["kuaile-de-nvzhanshi"] = (
    "保留原总谱30个演奏声部组，古筝与钢琴各自的上下谱表同册。"
    "铃鼓／三角铁为原同组换奏；合并吹管和合成低音依原称，分谱文件数不推定演奏员人数。"
)
WORK_SOURCE_GROUPS["kuaile-de-nvzhanshi"] = {
    "降B调单簧管1与2": (["单簧管"], []),
    "降B调低音单簧管": (["低音单簧管"], []),
    "降B调高音萨克斯": (["高音萨克斯"], []),
    "降E调中音萨克斯": (["中音萨克斯"], []),
    "降B调小号1与2": (["小号"], []),
    "铃鼓_三角铁": (["铃鼓", "三角铁"], []),
}


def observed_label(filename, slug=None):
    stem = filename.removesuffix(".pdf").split("｜")[-1]
    if slug == "chou-kong-shan":
        stem = re.sub(r"^愁空山_(?:第一乐章|第二乐章|第三乐章|全曲)_", "", stem)
    if slug == "dachao":
        for file_id, label in DACHAO_FILE_LABELS.items():
            if stem.startswith(f"{file_id}_{label}_"):
                stem = stem[len(file_id) + 1:]
                break
    if prefix := WORK_FILE_TITLE_PREFIXES.get(slug):
        stem = stem.removeprefix(prefix)
    if slug == "jiangjun-ling-limo":
        stem = re.sub(r"^(?:bangdi|qudi|sheng|yangqin|pipa|zhongruan|zheng|dagu|erhu[12])_", "", stem)
    if slug == "longyue-dongfang":
        stem = re.sub(r"^L\d{2}_", "", stem)
    if slug == "awashan":
        stem = re.sub(r"^[WP]\d{2}_", "", stem)
    elif slug == "carmen-suite-peng-xiuwen":
        stem = re.sub(r"^C\d{2}[ATP]?_", "", stem)
    if slug in RECOVERED_SCORE_SLUGS:
        stem = re.sub(r"^M[1-4]_[^_]+_", "", stem)
        stem = re.sub(r"^P\d+(?:[A-Z]+|_[A-Z]+)?_", "", stem)
    else:
        stem = re.sub(r"^(?:P?\d+[A-Z]*_)+", "", stem)
    stem = re.split(r"_(?:固定调|首调|五线谱|节奏谱|打击乐谱)", stem, maxsplit=1)[0]
    return re.sub(r"_整曲$", "", stem).strip()


def normalize(text):
    text = text.translate(TRAD).strip()
    text = re.sub(r"\s+(?:Diyin-Sheng|Daruan|Yangqin|Harp)$", "", text)
    text = re.sub(r"(?:\s*(?:[ⅠⅡⅢⅣⅤⅥⅦⅧ]|[IVX]+|[12]))$", "", text)
    text = re.sub(r"[（(][^）)]*[）)]", "", text)
    text = text.strip()
    return ALIASES.get(text, text)


def parse(label, slug=None):
    if slug == 'chunjie-xuqu' and label in ('唢呐／中音唢呐', '锣／大钹／大锣', '唢呐合谱', '锣兼奏'):
        return {'label': label, 'kind': 'reference', 'instruments': [], 'unresolved': []}
    if label in WORK_SOURCE_GROUPS.get(slug, {}):
        instruments, unresolved = WORK_SOURCE_GROUPS[slug][label]
        return {"label": label, "kind": "observed", "instruments": instruments, "unresolved": unresolved}
    if label in SOURCE_GROUPS:
        instruments, unresolved = SOURCE_GROUPS[label]
        return {"label": label, "kind": "observed", "instruments": instruments, "unresolved": unresolved}
    if label.startswith(("主旋律备用", "缺", "钢琴缺员接管")):
        return {"label": label, "kind": "reserve", "instruments": []}
    kind = "optional" if "可选" in label else "observed"
    text = re.sub(r"^打击乐\s+[IVX]+\s*·\s*", "", label.strip())
    trailing_variant = re.search(r"([（(])兼([^）)]+)[）)]$", text)
    if trailing_variant:
        text = text[:trailing_variant.start()] + "兼" + trailing_variant.group(2)
    breaks = r"[、／/・·]|(?<!低音)与|兼"
    names = list(dict.fromkeys(normalize(x) for x in re.split(breaks, text) if x.strip()))
    instruments = [name for name in names if name in CATEGORY and name not in AMBIGUOUS]
    unresolved = [name for name in names if name not in instruments]
    return {"label": label, "kind": kind, "instruments": instruments, "unresolved": unresolved}


def build(catalog, filenames):
    works = []
    for entry in catalog:
        slug = entry["slug"]
        lines = [parse(label, slug) for label in dict.fromkeys(
            observed_label(row["filename"], slug) for row in filenames.get(slug, [])
        )]
        works.append({
            "slug": slug,
            "title": entry["title"],
            "lines": lines,
            "note": SCOPE_NOTES.get(slug, ""),
        })
    return {
        "families": {family: list(dict.fromkeys(names.split())) for family, names in FAMILIES.items()},
        "searchAliases": INSTRUMENT_SEARCH_ALIASES,
        "works": works,
    }


if __name__ == "__main__":
    data = build(window_json(HERE.parent / "catalog.js"), window_json(HERE.parent / "parts-index.js"))
    assert data["works"] and all(item["lines"] for item in data["works"])
    (HERE / "rosters.json").write_text(
        json.dumps(data, ensure_ascii=False, separators=(",", ":")) + "\n",
        encoding="utf-8",
    )
