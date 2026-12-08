"""Pages and file integrity checks for campus-use, noncommercial arrangements."""

from collections import defaultdict
from hashlib import sha256
from html import escape
import json
from pathlib import Path
import score_publication


ROUTE='/scores/arrangements/licensed/'
WORK=ROUTE+'dream-space/'
MARCH=ROUTE+'triumphal-march/'
SUMMER=ROUTE+'summer-holiday/'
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


def march_card(api, scope=ACCESS):
    desc='麥文泰作曲。63 小节的独奏旋律，提供固定调与首调简谱。'
    attrs=api.filter_attr('凯旋曲 凱旋曲 麥文泰 麦文泰 Mun-Thye Mak 独奏 非商业 简谱',scope,
                          title='凯旋曲',formats=('固定调简谱','首调简谱'))
    return api.card('凯旋曲',desc,MARCH,badges=('CC BY-NC 4.0',),meta='独奏 · 2 份独立简谱',attrs=attrs)


def summer_card(api, scope=ACCESS):
    desc='麥文泰作曲。保留原和弦与反复导航，可选附和弦或旋律单行。'
    attrs=api.filter_attr('暑假 暑夏 麥文泰 麦文泰 Mun-Thye Mak 旋律 和弦 非商业 简谱',scope,
                          title='暑假',formats=('固定调简谱','首调简谱'))
    return api.card('暑假',desc,SUMMER,badges=('CC BY-NC 4.0',),meta='旋律谱 · 4 份独立简谱',attrs=attrs)


def checked_single_edition(route,measures,modes):
    slug=route.strip('/').split('/')[-1]
    edition=json.loads((ROOT/route.lstrip('/')/'edition.json').read_text(encoding='utf-8'))
    if edition['license']!='https://creativecommons.org/licenses/by-nc/4.0/' or edition['measures']!=measures:
        raise ValueError(f'Invalid source metadata for {slug}')
    if [row['path'] for row in edition['scores']]!=[f'parts/{mode}.pdf' for mode in modes]:
        raise ValueError(f'Score editions are incomplete or out of order for {slug}')
    verified_file(route+slug+'-book.pdf',edition['book_sha256'],'pdf')
    verified_file(route+slug+'-jianpu.zip',edition['zip_sha256'],'zip')
    for row in edition['scores']:
        verified_file(route+row['path'],row['sha256'],'pdf')
    return edition


def collection_records():
    """Index only existing licensed downloads; keep protected-work counts separate."""
    quartet=checked_edition()
    march=checked_single_edition(MARCH,63,('fixed','movable'))
    summer=checked_single_edition(SUMMER,42,('fixed-chords','movable-chords','fixed','movable'))
    specs=(
        (WORK,'梦空间','18/01-19','四重奏','简谱分谱',quartet,
         '96 份独立分谱（16 份全曲、80 份分段）',
         'D 大笛、中胡、大提琴、低音提琴。79 小节，附五段分谱；分段谱随 ZIP 提供。'),
        (MARCH,'凯旋曲','17/09-18','独奏旋律','独奏简谱',march,
         '2 份独奏简谱（固定调、首调）',
         '63 小节的单条独奏旋律，提供固定调和首调。未登记特定乐器声部。'),
        (SUMMER,'暑假','16/05-10','旋律谱（可附原和弦）','旋律简谱',summer,
         '4 份旋律简谱（两种调法，各有附和弦或单行版本）',
         '42 小节。保留原和弦及反复导航；附和弦版没有另配伴奏声部。'),
    )
    records=[]
    for route,title,opus,ensemble,notation,edition,file_summary,summary in specs:
        slug=route.strip('/').split('/')[-1]
        rows=edition.get('full_parts',edition.get('scores',[]))
        instruments=list(dict.fromkeys(row['part'] for row in rows if 'part' in row))
        part_links={row['part']:route+'#part-'+row['part_slug'] for row in rows if 'part' in row}
        records.append({
            'id':'licensed:'+slug,'slug':slug,'kind':ACCESS,'title':title,'url':route,
            'composer':'麥文泰（Mun-Thye Mak）','ensemble':ensemble,'format':notation,
            'version':'本站简谱 · 作品号 '+opus,'partCount':edition.get('parts_count',len(rows)),
            'fileSummary':file_summary,'instruments':instruments,'instrumentLinks':part_links,
            'movements':[],'summary':summary,
            'access':'本站直接下载 · CC BY-NC 4.0（署名、非商业）',
            'quality':'文件清单与 SHA-256 已核对；谱面校对记录见作品页',
            'rehearsal':'尚未登记实际试奏',
            'variants':list(dict.fromkeys(row.get('mode',row.get('label')) for row in rows)),
            'sourceLinks':[{'label':'作曲者曲目目录','url':edition['source_page']},
                           {'label':'作曲者原谱','url':edition['original_score']}],
            'license':{'label':'CC BY-NC 4.0','url':edition['license']},
            'downloads':[{'label':'简谱合订 PDF','url':route+slug+'-book.pdf'},
                         {'label':'独立谱与合订 ZIP','url':route+slug+'-jianpu.zip'}],
        })
    return records


def single_voice_downloads(api,route,measures,modes):
    slug=route.strip('/').split('/')[-1]
    edition=checked_single_edition(route,measures,modes)
    book=api.anchor(route+slug+'-book.pdf',f'打开合订 PDF · {edition["book_pages"]} 页','button primary')
    zipped=api.anchor(route+slug+'-jianpu.zip','下载独立谱与合订 ZIP','button')
    source=api.anchor(edition['original_score'],'查看作曲者原谱','button')
    actions='<div class="hero-actions">'+book+zipped+source+'</div>'
    scores=[]
    for row in edition['scores']:
        pages=row['pages']
        side='左' if row['first_page_side']=='left' else '右'
        scores.append(f'<li>{api.anchor(route+row["path"],row["label"])} <small>{pages} 页 · {side}页起</small></li>')
    return edition,actions,''.join(scores)


def single_voice_rights(api,route,edition,terms):
    catalogue=api.anchor(edition['source_page'],'作曲者曲目目录')
    license_url=api.anchor(edition['license'],'CC BY-NC 4.0 许可原文')
    printable=api.anchor(route+'README.md','署名与印用说明')
    evidence=api.anchor(route+'edition.json','文件校验及音符统计')
    return api.block('原谱与使用许可',f'<p>{terms}</p><p class="actions">{catalogue}{license_url}{printable}{evidence}</p>')


def build_march(api):
    edition,actions,scores=single_voice_downloads(api,MARCH,63,('fixed','movable'))
    intro='麥文泰（Mun-Thye Mak）作曲，作品号 17/09-18。全曲 63 小节，提供固定调和首调两种简谱。'
    detail=api.hero('非商业授权独奏','凯旋曲',intro,actions)
    detail+=score_publication.free_work_evidence(api,edition,composer_source=True)
    detail+=api.block('全曲简谱','<ul data-march-parts>'+scores+'</ul><p>首调版从 1=G 开始，第 34 小节换为 1=C。按提示左开印刷，两页可并排。</p>')
    terms='原作 © 2017–2026 Mun-Thye Mak。国乐同台将五线谱转写为简谱，按署名—非商业性使用 4.0 国际许可提供。转载或改编时请保留原作署名、许可与改动说明。'
    detail+=single_voice_rights(api,MARCH,edition,terms)
    api.output(MARCH,'凯旋曲 · 独奏简谱',intro,detail,active='/scores/open/')


def build_summer(api):
    edition,actions,scores=single_voice_downloads(api,SUMMER,42,('fixed-chords','movable-chords','fixed','movable'))
    intro='麥文泰（Mun-Thye Mak）作曲，作品号 16/05-10。42 小节，提供附原谱和弦及旋律单行两种读法。'
    detail=api.hero('非商业授权旋律谱','暑假',intro,actions)
    detail+=score_publication.free_work_evidence(api,edition,composer_source=True)
    detail+=api.block('全曲简谱','<ul data-summer-parts>'+scores+'</ul><p>按左页起印可两页并排。谱面保留两房、D.S. 及 Coda，和弦按原谱保留字母与转位。</p>')
    terms='原作 © 2016–2026 Mun-Thye Mak。国乐同台将原五线旋律及和弦谱转写为简谱，按署名—非商业性使用 4.0 国际许可提供。转载或改编时请保留原作署名、许可与改动说明。'
    detail+=single_voice_rights(api,SUMMER,edition,terms)
    api.output(SUMMER,'暑假 · 旋律简谱',intro,detail,active='/scores/open/')


def directory_link(api):
    return '<div class="hero-actions">'+api.anchor(ROUTE,ACCESS,'button')+'</div>'


def build(api):
    edition=checked_edition()
    copy='从经作曲者明确许可的谱本出发，收录可免费获取的简谱和供试奏的编制。每首均列出署名、原谱及具体使用条件。'
    directory=api.hero('高校乐团用谱','非商业授权简谱',copy)
    directory+=api.block('可下载的分谱',api.grid([search_card(api),march_card(api),summer_card(api)]))
    directory+=api.block('准备投稿',f'<p>如果你愿意分享原创或获授权的套谱，请附上署名、编制和允许他人使用、改编、分发的具体范围。</p><p>{api.anchor("/scores/community/share/?type=score#share-draft","提交乐谱线索","button")}</p>')
    api.output(ROUTE,'非商业授权简谱',copy,directory,active='/scores/open/')

    copy='麥文泰（Mun-Thye Mak）四重奏，作品号 18/01-19。D 大笛、中胡、大提琴、低音提琴。全曲 79 小节，附五段分谱。'
    book=api.anchor(WORK+'dream-space-book.pdf',f'打开合订 PDF · {edition["book_pages"]} 页','button primary')
    zipped=api.anchor(WORK+'dream-space-jianpu.zip',f'下载 {edition["parts_count"]} 份分谱 ZIP','button')
    source=api.anchor(edition['original_score'],'查看作曲者总谱','button')
    detail=api.hero('非商业授权四重奏','梦空间',copy,'<div class="hero-actions">'+book+zipped+source+'</div>')
    detail+=score_publication.free_work_evidence(api,edition,composer_source=True)
    grouped=defaultdict(list)
    for row in edition['full_parts']:
        version=row['mode'].replace(' · ','，')
        link=api.anchor(WORK+row['path'],version)
        side='左' if row['first_page_side']=='left' else '右'
        grouped[row['part']].append(f'<li>{link} <small>{row["pages"]} 页 · {side}页起</small></li>')
    part_slugs={row['part']:row['part_slug'] for row in edition['full_parts']}
    cards=[f'<article class="card" id="part-{escape(part_slugs[part],quote=True)}"><h3>{escape(part)}</h3><ul>{"".join(grouped[part])}</ul></article>' for part in PARTS]
    detail+=api.block('全曲独立分谱',api.grid(cards)+'<p>意识、潜意识、无意识、意识过渡、回意识的单段分谱随上方 ZIP 一同提供。低音提琴沿用原记谱，实际低八度。</p>')
    terms='原作 © 2018–2026 Mun-Thye Mak。国乐同台进行简谱转写、版式编辑并加上取自原作的旋律提示，使用署名—非商业性使用 4.0 国际许可。引用或分发时保留原作署名与改动说明。商业使用请向权利人另行取得许可。'
    catalogue=api.anchor(edition['source_page'],'作曲者曲目及原分谱')
    license_url=api.anchor(edition['license'],'CC BY-NC 4.0 许可原文')
    printable=api.anchor(WORK+'README.md','署名与印用说明')
    detail+=api.block('原谱与使用许可',f'<p>{terms}</p><p class="actions">{catalogue}{license_url}{printable}</p>')
    evidence=api.anchor(WORK+'edition.json','查看文件校验及印用记录')
    detail+=api.block('校对记录',f'<p>四件独立五线谱分谱和总谱逐项对照 1,092 枚音头。每份简谱均核对实际印出的数字、八度点与基本时值。合订本目录可点击，保留每个谱位的指定起页。</p><p>{evidence}</p>')
    api.output(WORK,'梦空间 · 四重奏简谱',copy,detail,active='/scores/open/')
    build_march(api)
    build_summer(api)
