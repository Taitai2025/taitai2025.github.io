"""Pages and file integrity checks for campus-use, noncommercial arrangements."""

from collections import defaultdict
from hashlib import sha256
from html import escape
import json
from pathlib import Path


ROUTE='/scores/arrangements/licensed/'
WORK=ROUTE+'dream-space/'
ROOT=Path(__file__).resolve().parent.parent
MODE_ORDER=('fixed-guide','movable-guide','fixed','movable')
PARTS=('大笛','中胡','大提琴','低音提琴')
ACCESS='非商业授权简谱'


def verified_file(route, expected_digest, kind):
    path=ROOT/route.lstrip('/')
    contents=path.read_bytes()
    magic={'pdf':b'%PDF-','zip':b'PK\x03\x04'}[kind]
    if not contents.startswith(magic) or sha256(contents).hexdigest()!=expected_digest:
        raise ValueError(f'Licensed download does not match its published fingerprint: {route}')


def checked_edition():
    data=json.loads((ROOT/WORK.lstrip('/')/'edition.json').read_text(encoding='utf-8'))
    if data['license']!='https://creativecommons.org/licenses/by-nc/4.0/' or data['license_name']!='CC BY-NC 4.0':
        raise ValueError('Unexpected rights statement for Dreamsphere quartet')
    if data['parts_count']!=96 or tuple(data['original_heads'])!=PARTS or data['book_pages']<1:
        raise ValueError('The quartet requires every selection and all four modes')
    verified_file(WORK+'dream-space-book.pdf',data['book_sha256'],'pdf')
    verified_file(WORK+'dream-space-jianpu.zip',data['zip_sha256'],'zip')
    modes=defaultdict(list)
    for row in data['full_parts']:
        expected=f'parts/full/{row["part_slug"]}/{row["mode_slug"]}.pdf'
        if row['part'] not in PARTS or row['path']!=expected or row['mode_slug'] not in MODE_ORDER:
            raise ValueError('Malformed full-part entry')
        modes[row['part']].append(row['mode_slug'])
        verified_file(WORK+expected,row['sha256'],'pdf')
    if any(tuple(modes[part])!=MODE_ORDER for part in PARTS):
        raise ValueError('An original quartet instrument is absent or has duplicate modes')
    return data


def search_card(api, scope=ACCESS):
    desc='麥文泰作曲。D 大笛、中胡、大提琴、低音提琴。固定调与首调四式，带原作旋律提示的版本可供选用。'
    attrs=api.filter_attr('梦空间 夢空間 麥文泰 麦文泰 Mun-Thye Mak D大笛 竹笛 中胡 大提琴 低音提琴 四重奏 非商业 简谱',scope,
                          title='梦空间',formats=('固定调简谱','首调简谱'))
    return api.card('梦空间',desc,WORK,badges=('CC BY-NC 4.0',),meta='四重奏 · 96 份独立分谱',attrs=attrs)


def directory_link(api):
    return '<div class="hero-actions">'+api.anchor(ROUTE,ACCESS,'button')+'</div>'


def build(api):
    edition=checked_edition()
    copy='从经作曲者明确许可的谱本出发，收录可免费获取的简谱和供试奏的编制。每首均列出署名、原谱及具体使用条件。'
    directory=api.hero('高校乐团用谱','非商业授权简谱',copy)
    directory+=api.block('可下载的分谱',api.grid([search_card(api)]))
    directory+=api.block('准备投稿',f'<p>如果你愿意分享原创或获授权的套谱，请附上署名、编制和允许他人使用、改编、分发的具体范围。</p><p>{api.anchor("/scores/community/share/?type=score#share-draft","提交乐谱线索","button")}</p>')
    api.output(ROUTE,'非商业授权简谱',copy,directory,active='/scores/open/')

    copy='麥文泰（Mun-Thye Mak）四重奏，作品号 18/01-19。D 大笛、中胡、大提琴、低音提琴。全曲 79 小节，附五段分谱。'
    book=api.anchor(WORK+'dream-space-book.pdf',f'打开合订 PDF · {edition["book_pages"]} 页','button primary')
    zipped=api.anchor(WORK+'dream-space-jianpu.zip',f'下载 {edition["parts_count"]} 份分谱 ZIP','button')
    source=api.anchor(edition['original_score'],'查看作曲者总谱','button')
    detail=api.hero('非商业授权四重奏','梦空间',copy,'<div class="hero-actions">'+book+zipped+source+'</div>')
    grouped=defaultdict(list)
    for row in edition['full_parts']:
        version=row['mode'].replace(' · ','，')
        link=api.anchor(WORK+row['path'],version)
        side='左' if row['first_page_side']=='left' else '右'
        grouped[row['part']].append(f'<li>{link} <small>{row["pages"]} 页 · {side}页起</small></li>')
    cards=[f'<article class="card"><h3>{escape(part)}</h3><ul>{"".join(grouped[part])}</ul></article>' for part in PARTS]
    detail+=api.block('全曲独立分谱',api.grid(cards)+'<p>意识、潜意识、无意识、意识过渡、回意识的单段分谱随上方 ZIP 一同提供。低音提琴沿用原记谱，实际低八度。</p>')
    terms='原作 © 2018–2026 Mun-Thye Mak。国乐同台进行简谱转写、版式编辑并加上取自原作的旋律提示，使用署名—非商业性使用 4.0 国际许可。引用或分发时保留原作署名与改动说明。商业使用请向权利人另行取得许可。'
    catalogue=api.anchor(edition['source_page'],'作曲者曲目及原分谱')
    license_url=api.anchor(edition['license'],'CC BY-NC 4.0 许可原文')
    printable=api.anchor(WORK+'README.md','署名与印用说明')
    detail+=api.block('原谱与使用许可',f'<p>{terms}</p><p class="actions">{catalogue}{license_url}{printable}</p>')
    evidence=api.anchor(WORK+'edition.json','查看文件校验及印用记录')
    detail+=api.block('校对记录',f'<p>四件独立五线谱分谱和总谱逐项对照 1,092 枚音头。每份简谱均核对实际印出的数字、八度点与基本时值。合订本目录可点击，保留每个谱位的指定起页。</p><p>{evidence}</p>')
    api.output(WORK,'梦空间 · 四重奏简谱',copy,detail,active='/scores/open/')
