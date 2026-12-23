"""Validate public per-orchestra data and render it without running submitted code."""
from datetime import date
from hashlib import sha256
from html import escape
import io
import ipaddress
import json
from pathlib import Path
import re
import struct
import subprocess
from urllib.parse import parse_qsl, urlsplit

import campus_events

ROOT = Path(__file__).resolve().parent.parent
DIRECTORY = 'scores/orchestras/contributions'
SLUG = re.compile(r'[a-z0-9]+(?:-[a-z0-9]+)*\Z')
LIMITS = {'profile.json':128*1024,'events.json':512*1024,'media.json':128*1024,'README.md':64*1024}
SECRET = re.compile(r'-----BEGIN (?:RSA |EC |OPENSSH )?PRIVATE KEY-----|\b(?:gh[pousr]_[A-Za-z0-9]{30,}|github_pat_[A-Za-z0-9_]{40,}|Score-[A-Za-z0-9_-]{20,})\b')
PRIVATE_QUERY = {'token','access_token','password','secret','signature','sig','auth','authorization','ticket','key','api_key','x-amz-signature','x-amz-credential','x-goog-signature'}

def require(ok, message):
    if not ok: raise ValueError(message)

def fields(obj, allowed, required, label):
    require(isinstance(obj,dict),label+': 应为JSON对象')
    require(not(set(obj)-set(allowed)),label+': 存在未允许字段 '+', '.join(sorted(set(obj)-set(allowed))))
    require(set(required)<=set(obj),label+': 缺少必要字段')

def text(value, label, maximum=3000, empty=False):
    require(isinstance(value,str) and (empty or value.strip()) and len(value)<=maximum,label+': 文字为空或过长')
    require(not any(ord(c)<32 and c not in '\n\r\t' for c in value),label+': 含控制字符')
    require(not SECRET.search(value),label+': 含疑似非公开凭据或谱件口令')
    return value

def public_url(value):
    text(value,'公开链接',2000)
    u=urlsplit(value)
    require(u.scheme=='https' and u.hostname and not u.username and not u.password and not u.port,'来源必须是无凭据的HTTPS公开链接')
    host=u.hostname.lower()
    require(host not in {'localhost','127.0.0.1','::1'} and '.' in host and not host.endswith(('.local','.internal','.localhost')),'不能使用本机或内部链接')
    try:ipaddress.ip_address(host)
    except ValueError:pass
    else:raise ValueError('公开来源请使用机构域名')
    require(not({k.lower() for k,v in parse_qsl(u.query)} & PRIVATE_QUERY),'不能提交临时授权、密码或会话链接')
    require(not (host=='mp.weixin.qq.com' and u.path not in {'/s'} and not u.path.startswith('/s/')),'公众号仅收公开文章链接')
    require('\\' not in value,'链接不能含反斜杠')
    return value

def links(rows,label):
    require(isinstance(rows,list) and len(rows)<=30,label+': 链接数无效')
    seen=set()
    for row in rows:
        fields(row,('label','url','publishedOn'),('label','url'),label)
        text(row['label'],label,200);public_url(row['url'])
        require(row['url'] not in seen,label+': 重复链接');seen.add(row['url'])
        if row.get('publishedOn'):date.fromisoformat(row['publishedOn'])

def unique_pairs(pairs):
    result={}
    for k,v in pairs:
        require(k not in result,'JSON含重复字段: '+k);result[k]=v
    return result

class PublicTree:
    def __init__(self,repo=ROOT,ref=None):self.repo=Path(repo).resolve();self.ref=ref
    def git(self,*args):
        result=subprocess.run(['git','--no-optional-locks','--no-replace-objects','-c','protocol.allow=never','-c','core.fsmonitor=false','-C',str(self.repo),*args],stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=40)
        require(result.returncode==0,'本地Git只读查询失败');return result.stdout
    def files(self):
        if self.ref:
            raw=self.git('ls-tree','-r','-z','--full-tree',self.ref,'--',DIRECTORY)
            result=[]
            for line in raw.split(b'\0'):
                if not line:continue
                meta,path=line.split(b'\t',1)
                require(meta.split()[0]==b'100644' and meta.split()[1]==b'blob','投稿目录不能含可执行文件、符号链接或子模块')
                result.append(path.decode('utf-8'))
            return result
        base=self.repo/DIRECTORY
        if not base.exists():return []
        result=[]
        for p in base.rglob('*'):
            require(not p.is_symlink(),'投稿目录不能含符号链接')
            if p.is_file():result.append(p.relative_to(self.repo).as_posix())
        return result
    def read(self,path,maximum):
        require(path.startswith(DIRECTORY+'/') and '..' not in path.split('/') and '\\' not in path,'投稿路径越界')
        if self.ref:
            size=int(self.git('cat-file','-s',self.ref+':'+path))
            require(size<=maximum,'投稿文件过大: '+path)
            return self.git('cat-file','blob',self.ref+':'+path)
        p=self.repo/path
        require(p.resolve().is_relative_to((self.repo/DIRECTORY).resolve()) and not p.is_symlink(),'投稿路径越界')
        require(p.stat().st_size<=maximum,'投稿文件过大: '+path)
        return p.read_bytes()
    def json(self,path,maximum):
        raw=self.read(path,maximum);text(raw.decode('utf-8'),'公开JSON',maximum)
        return json.loads(raw,object_pairs_hook=unique_pairs)

def image_size(raw,extension):
    if extension=='.png':
        require(raw.startswith(b'\x89PNG\r\n\x1a\n') and raw[12:16]==b'IHDR' and len(raw)>=24,'PNG格式与扩展名不符')
        return struct.unpack('>II',raw[16:24])
    if extension=='.webp':
        require(raw[:4]==b'RIFF' and raw[8:12]==b'WEBP' and len(raw)>=30,'WebP格式与扩展名不符')
        kind=raw[12:16]
        if kind==b'VP8X':return int.from_bytes(raw[24:27],'little')+1,int.from_bytes(raw[27:30],'little')+1
        if kind==b'VP8L':
            require(raw[20]==47,'WebP编码无效');v=int.from_bytes(raw[21:25],'little');return (v&16383)+1,((v>>14)&16383)+1
        require(kind==b'VP8 ' and raw[23:26]==b'\x9d\x01\x2a','WebP编码无效')
        return struct.unpack('<H',raw[26:28])[0]&16383,struct.unpack('<H',raw[28:30])[0]&16383
    require(extension in {'.jpg','.jpeg'} and raw[:2]==b'\xff\xd8','JPEG格式与扩展名不符')
    i=2
    while i+4<len(raw):
        if raw[i]!=255:i+=1;continue
        while i<len(raw) and raw[i]==255:i+=1
        marker=raw[i];i+=1
        if marker in {0,1,216,217,*range(208,216)}:continue
        length=int.from_bytes(raw[i:i+2],'big');require(length>=2,'JPEG段无效')
        if marker in {192,193,194,195,197,198,199,201,202,203,205,206,207}:
            return int.from_bytes(raw[i+5:i+7],'big'),int.from_bytes(raw[i+3:i+5],'big')
        i+=length
    raise ValueError('JPEG缺少尺寸信息')

def validate_one(tree,slug,paths):
    require(bool(SLUG.fullmatch(slug)),'乐团slug格式无效')
    base=DIRECTORY+'/'+slug+'/'
    names=[p[len(base):] for p in paths]
    require(len(names)<=204,'每团文件数不能超过204')
    for name in names:
        require(name in LIMITS or bool(re.fullmatch(r'media/[a-z0-9]+(?:[-_][a-z0-9]+)*\.(?:jpg|jpeg|png|webp|pdf)',name)),'目录内有未允许文件: '+name)
    require({'profile.json','events.json','media.json'}<=set(names),'每团需有profile.json、events.json、media.json')
    profile=tree.json(base+'profile.json',LIMITS['profile.json']);events=tree.json(base+'events.json',LIMITS['events.json']);media=tree.json(base+'media.json',LIMITS['media.json'])
    profile_required=('schemaVersion','orchestraSlug','state','name','university','country','city','summary','intro','sections','sourceLinks','officialLinks','credit','updatedOn')
    fields(profile,(*profile_required,'coverMediaId','publicationBasis','aliases','honors','videoLinks','founded'),profile_required,'简介')
    fields(events,('schemaVersion','orchestraSlug','events'),('schemaVersion','orchestraSlug','events'),'活动')
    fields(media,('schemaVersion','orchestraSlug','media'),('schemaVersion','orchestraSlug','media'),'媒体')
    for obj in (profile,events,media):require(type(obj['schemaVersion']) is int and obj['schemaVersion']==1 and obj['orchestraSlug']==slug,'文件slug必须与本团目录完全一致')
    require(profile['state'] in {'draft','ready'},'state只允许draft或ready')
    require(profile.get('publicationBasis','member') in {'member','public-source'},'publicationBasis无效')
    updated = date.fromisoformat(profile['updatedOn'])
    if 'founded' in profile:
        year = profile['founded']
        require(isinstance(year,str) and bool(re.fullmatch(r'[1-9][0-9]{3}', year))
                and int(year) <= updated.year, '成立年份需为不晚于更新年份的四位数字')
    for key in ('name','university','country','city','credit'):text(profile[key],key,240)
    aliases=profile.get('aliases',[])
    require(isinstance(aliases,list) and len(aliases)<=12,'aliases应为不超过12个公开别名')
    for alias in aliases:text(alias,'公开别名',120)
    text(profile['summary'],'简介摘要',600)
    require(isinstance(profile['intro'],list) and 1<=len(profile['intro'])<=12,'intro应为1–12段文字')
    for value in profile['intro']:text(value,'简介正文',2400)
    require(isinstance(profile['sections'],list) and len(profile['sections'])<=12,'sections应为声部名称列表')
    for value in profile['sections']:text(value,'声部',80)
    links(profile['sourceLinks'],'资料来源');links(profile['officialLinks'],'公开官方入口')
    require(profile['sourceLinks'],'简介至少提供一项公开来源')
    links(profile.get('videoLinks', []),'视频与排练记录')
    honors = profile.get('honors', [])
    require(isinstance(honors, list) and len(honors) <= 12, '最多登记12项荣誉')
    for honor in honors:
        keys = ('dateLabel', 'title', 'description', 'sourceLinks')
        fields(honor, keys, keys, '荣誉记录')
        text(honor['dateLabel'], '荣誉日期', 100)
        text(honor['title'], '荣誉名称', 240)
        text(honor['description'], '荣誉内容', 2400)
        links(honor['sourceLinks'], '荣誉来源')
        require(honor['sourceLinks'], '每项荣誉需有公开来源')
    require(isinstance(events['events'],list) and len(events['events'])<=100,'单团活动记录最多100项')
    require(isinstance(media['media'],list) and len(media['media'])<=200,'单团媒体最多200项')
    event_map={};media_map={};local_media=set();total=0
    for event in events['events']:
        required = ('id','title','date','dateLabel','time','city','venue','status','description','programmeStatus','programme','sourceLinks','mediaIds')
        fields(event,(*required,'utcOffset','sourceNote','programmeIsSinglePerformance'),required,'活动记录')
        require(event['id'].startswith(slug+'-') and SLUG.fullmatch(event['id']) and event['id'] not in event_map,'活动ID需以本团slug开头且不重复')
        event_map[event['id']]=event
        for key in ('title','dateLabel','city','venue'):text(event[key],key,240)
        text(event['description'],'活动说明',3000)
        require(event['status'] in {'scheduled','completed','cancelled','postponed'},'活动状态无效')
        if event['date'] is not None:date.fromisoformat(event['date'])
        require(event['time'] is None or bool(re.fullmatch(r'(?:[01][0-9]|2[0-3]):[0-5][0-9]',event['time'])),'时间应为HH:MM或null')
        offset = event.get('utcOffset')
        if offset is not None:
            valid = isinstance(offset,str) and offset != '-00:00' and re.fullmatch(r'[+-](?:(?:0[0-9]|1[0-3]):[0-5][0-9]|14:00)',offset)
            require(valid and event['date'] and event['time'],'utcOffset须填写活动当地UTC偏移（如+08:00），需要确切日期与时间')
        require(event['programmeStatus'] in {'not-announced','selection','complete'},'programmeStatus无效')
        require(isinstance(event['programme'],list) and len(event['programme'])<=100,'节目单无效')
        require(event['programmeStatus']!='not-announced' or not event['programme'],'未公布节目单不能填写猜测曲目')
        require(event['programmeStatus']=='not-announced' or bool(event['programme']),'已公布节目单应填写实际曲目')
        for work in event['programme']:
            fields(work,('title','composer','note'),('title',),'节目曲目');text(work['title'],'曲名',200)
            for key in ('composer','note'):
                if key in work:text(work[key],key,500,empty=True)
        if 'sourceNote' in event:
            text(event['sourceNote'],'供稿出处',720)
        require(type(event.get('programmeIsSinglePerformance', True)) is bool,'节目是否属于同一场演出须为布尔值')
        links(event['sourceLinks'],'活动原始公告')
        require(event['sourceLinks'] or (event['status']=='completed' and event.get('sourceNote')), '活动需提供公开公告或原始依据')
        require(isinstance(event['mediaIds'],list) and len(set(event['mediaIds']))==len(event['mediaIds']),'活动媒体引用重复')
    for item in media['media']:
        fields(item,('id','kind','url','caption','credit','sourceUrl','rights','publicDisplayApproved','eventIds','width','height','pages'),('id','kind','url','caption','credit','sourceUrl','rights','publicDisplayApproved','eventIds'),'媒体记录')
        require(SLUG.fullmatch(item['id']) and item['id'].startswith(slug+'-') and item['id'] not in media_map,'媒体ID需以本团slug开头且不重复')
        media_map[item['id']]=item
        require(item['kind'] in {'photo','poster','programme'},'媒体仅收照片、海报、节目单')
        for key in ('caption','credit','rights'):text(item[key],key,1000)
        public_url(item['sourceUrl']);require(type(item['publicDisplayApproved']) is bool,'公开展示许可需为true或false')
        require(isinstance(item['eventIds'],list) and len(item['eventIds'])==len(set(item['eventIds'])) and all(i in event_map for i in item['eventIds']),'媒体不能关联他团、重复或不存在活动')
        if item['url'].startswith('media/'):
            require(item['publicDisplayApproved'],'未确认可公开的原件不能上传；可只提交公开原站链接')
            name=item['url'];require(base+name in paths,'媒体文件不存在或越界')
            require(name not in local_media,'同一媒体文件重复登记');local_media.add(name)
            ext=Path(name).suffix.lower();maximum=20*1024**2 if ext=='.pdf' else 12*1024**2
            raw=tree.read(base+name,maximum);total+=len(raw)
            if ext=='.pdf':
                require(item['kind'] in {'programme','poster'} and raw.startswith(b'%PDF-'),'PDF仅收海报/节目单')
                from pypdf import PdfReader
                pdf=PdfReader(io.BytesIO(raw));require(not pdf.is_encrypted,'不收加密PDF或谱件口令')
                require(type(item.get('pages')) is int and 1<=item['pages']==len(pdf.pages)<=20,'PDF页数需与实际一致，且不超过20页')
                catalog=pdf.trailer['/Root'];require(not any(k in catalog for k in ('/OpenAction','/AA')),'PDF不能附带自动执行动作')
                require(not any(k in catalog.get('/Names',{}) for k in ('/JavaScript','/EmbeddedFiles')),'PDF不能含脚本或嵌入文件')
            else:
                size=image_size(raw,ext);require(all(type(item.get(k)) is int and 0<item[k]<=10000 for k in ('width','height')),'图片需填写真实尺寸，最长边不超过10000')
                require(size==(item['width'],item['height']),'图片尺寸与文件不符')
        else:public_url(item['url'])
    if profile.get('coverMediaId') is not None:
        cover_id=profile['coverMediaId']
        text(cover_id,'封面照片 ID',200)
        cover=media_map.get(cover_id)
        require(cover and cover['kind']=='photo' and cover['publicDisplayApproved'] and
                Path(urlsplit(cover['url']).path).suffix.lower() in {'.jpg','.jpeg','.png','.webp'},
                '封面需登记为获准公开展示的照片，并提供可直接加载的图片地址')
    require(total<=50*1024**2,'每团上传媒体总量不能超过50MiB')
    require(local_media=={n for n in names if n.startswith('media/')},'存在未登记或无许可说明的媒体文件')
    for event in event_map.values():
        require(all(i in media_map and event['id'] in media_map[i]['eventIds'] for i in event['mediaIds']),'活动媒体归属必须双向对应')
    for item in media_map.values():
        require(all(item['id'] in event_map[i]['mediaIds'] for i in item['eventIds']),'媒体活动归属必须双向对应')
    for name in names:
        if name in LIMITS and name.endswith('.md'):text(tree.read(base+name,LIMITS[name]).decode('utf-8'),'公开说明',LIMITS[name])
    return {'profile':profile,'events':events['events'],'media':media['media']}

def load_all(repo=ROOT,ref=None):
    tree=PublicTree(repo,ref);groups={}
    for path in tree.files():
        parts=path.split('/');require(len(parts)>=5,'投稿文件需放入本团目录')
        slug=parts[3];groups.setdefault(slug,[]).append(path)
    return {slug:validate_one(tree,slug,paths) for slug,paths in sorted(groups.items())}

def publication_records(repo=ROOT, records=None):
    records=load_all(repo) if records is None else records
    settings=json.loads((repo/'scores/orchestras/data.json').read_text(encoding='utf-8'))
    if not settings.get('pilotOnly'):
        return records
    pilot_slugs = [group['slug'] for group in settings['orchestras']] + settings.get('pilotContributions', [])
    return {slug: records[slug] for slug in dict.fromkeys(pilot_slugs) if slug in records}


def scoped_changes(repo,base,head,slug=None):
    require(re.fullmatch(r'[0-9a-f]{40}',base) and re.fullmatch(r'[0-9a-f]{40}',head),'base/head需为完整提交SHA')
    tree=PublicTree(repo,head)
    paths=[p.decode('utf-8') for p in tree.git('diff','--no-ext-diff','--no-textconv','--no-renames','--name-only','-z',base,head,'--').split(b'\0') if p]
    require(paths,'PR没有变更')
    slugs=set()
    for path in paths:
        require(path.startswith(DIRECTORY+'/'),'投稿PR只能修改本团contributions目录；不修改生成页或脚本')
        pieces=path.split('/');require(len(pieces)>=5 and SLUG.fullmatch(pieces[3]),'投稿路径格式无效');slugs.add(pieces[3])
    require(len(slugs)==1,'一个投稿PR只允许一个乐团，不可跨团修改')
    chosen=next(iter(slugs));require(slug is None or chosen==slug,'变更目录与指定乐团不一致')
    if base!=head:
        before=PublicTree(repo,base);old=before.files();profile=DIRECTORY+'/'+chosen+'/profile.json'
        if profile in old:
            a=before.json(profile,LIMITS['profile.json']);b=tree.json(profile,LIMITS['profile.json'])
            require(a['name']==b['name'] and a['university']==b['university'],'团名或学校身份更改请由维护者单独核对，不在普通投稿PR中改归属')
            require(a.get('publicationBasis','member')==b.get('publicationBasis','member'),
                    '公开来源整理转为本人投稿须由维护者确认')
        else:
            b=tree.json(profile,LIMITS['profile.json'])
            require(b.get('publicationBasis','member')=='member','公开来源整理须由站点维护者审核')
    records=load_all(repo,head);require(chosen in records,'不能删除整团投稿目录')
    return chosen,len(paths),records[chosen]

def asset_url():return '/scores/orchestras/contributions.css?v='+sha256((ROOT/'scores/orchestras/contributions.css').read_bytes()).hexdigest()[:12]
def e(value):return escape(str(value),quote=True)
def source_html(rows):return '<ul class="contribution-sources">'+''.join(f'<li><a href="{e(x["url"])}" target="_blank" rel="noopener noreferrer">{e(x["label"])}</a></li>' for x in rows)+'</ul>'
def media_url(slug,item):return '/'+DIRECTORY+'/'+slug+'/'+item['url'] if item['url'].startswith('media/') else item['url']

def media_note_id(slug, item):
    fingerprint = sha256((item['credit'] + '\0' + item['rights']).encode('utf-8')).hexdigest()[:12]
    return slug + '-media-notes-' + fingerprint


def media_note_href(slug, item):
    return '/scores/orchestras/' + slug + '/#' + media_note_id(slug, item)


def media_source_label(slug, item):
    source = urlsplit(item['sourceUrl'])
    local = source.hostname == 'taitai2025.github.io' and source.path == '/scores/orchestras/' + slug + '/'
    return ('资料说明' if source.fragment == 'sources' else '活动记录') if local else '原始出处'


def media_notes_html(record):
    """Keep provenance and usage terms once per credited set, linked from every image."""
    slug = record['profile']['orchestraSlug']
    groups = {}
    for item in record['media']:
        groups.setdefault(media_note_id(slug, item), []).append(item)
    notes = []
    for identifier, items in groups.items():
        first = items[0]
        captions = []
        for item in items:
            url = media_url(slug, item)
            source_label = media_source_label(slug, item)
            source = ''
            if source_label != '资料说明' and item['sourceUrl'] != url:
                source = f' · <a href="{e(item["sourceUrl"])}">{source_label}</a>'
            captions.append(f'<li><a href="{e(url)}">{e(item["caption"])}</a>{source}</li>')
        notes.append(f'<article id="{e(identifier)}" class="orchestra-media-note">'
                     f'<h4>{e(first["credit"])}</h4><p>{e(first["rights"])}</p>'
                     f'<ul>{"".join(captions)}</ul></article>')
    return '<div class="orchestra-media-notes"><h3>图片与节目资料说明</h3>' + ''.join(notes) + '</div>' if notes else ''


def contribution_actions(slug):
    editor = '/scores/orchestras/workbench/?orchestra=' + e(slug)
    return (f'<p><a href="{editor}&amp;mode=profile">整理本团介绍更新</a> · '
            f'<a href="{editor}">整理本团演出资料</a> · '
            '<a href="/scores/orchestras/submit/">发送照片或更正资料</a></p>')


def event_time_html(event):
    label = event['date'] or event['dateLabel']
    if event['time']:
        label += ' ' + event['time']
    if offset := event.get('utcOffset'):
        timestamp = event['date'] + 'T' + event['time'] + offset
        return f'<time datetime="{e(timestamp)}">{e(label)}（UTC{e(offset)}）</time>'
    if event['date']:
        return f'<time datetime="{e(event["date"])}">{e(label)}</time>'
    return e(label)

def event_html(record,event):
    slug=record['profile']['orchestraSlug'];media={m['id']:m for m in record['media']}
    status={'scheduled':'演出公告','completed':'活动记录','cancelled':'已取消','postponed':'已延期'}[event['status']]
    programme=''
    if event['programme']:
        label={'selection':'已公布部分曲目','complete':'完整节目单'}[event['programmeStatus']]
        programme='<h4>'+label+'</h4><ol>'+''.join('<li>'+e(w['title'])+(' · '+e(w['composer']) if w.get('composer') else '')+(' <small>'+e(w['note'])+'</small>' if w.get('note') else '')+'</li>' for w in event['programme'])+'</ol>'
    pictures=''
    for mid in event['mediaIds']:
        item=media[mid];url=media_url(slug,item)
        image=''
        if item['publicDisplayApproved'] and item['kind'] in {'photo','poster'} and not urlsplit(url).path.lower().endswith('.pdf'):
            width, height = item.get('width'), item.get('height')
            dimensions = ''
            if all(type(size) is int and 0 < size <= 10000 for size in (width, height)):
                dimensions = f' width="{width}" height="{height}"'
            image = (f'<a href="{e(url)}"><img src="{e(url)}" alt="{e(item["caption"])}"'
                     f'{dimensions} loading="lazy" decoding="async"></a>')
        pictures+=f'<figure>{image}<figcaption><a href="{e(url)}">{e(item["caption"])}</a> · {e(item["credit"])} · <a href="{e(media_note_href(slug,item))}">图片与节目资料说明</a></figcaption></figure>'
    source_note=f'<p class="meta">{e(event["sourceNote"])}</p>' if event.get('sourceNote') else ''
    sources=source_html(event['sourceLinks']) if event['sourceLinks'] else ''
    return f'<article class="contributed-event" id="{e(event["id"])}"><p class="meta">{event_time_html(event)}<span>{e(event["city"])} · {e(status)}</span></p><h3>{e(event["title"])}</h3><p>{e(event["venue"])}</p><p>{e(event["description"])}</p>{programme}{pictures}{source_note}{sources}</article>'

def archive_event_key(event):
    if event['date']:
        return tuple(int(part) for part in event['date'].split('-'))
    match = re.search(r'(?<!\d)(\d{4})(?:[-年./ ]+(\d{1,2}))?', event['dateLabel'])
    return (int(match[1]), int(match[2] or 0), 0) if match else (0, 0, 0)


def detail_section(record, *, include_summary=True, standalone=False, gallery=''):
    if not record or record['profile']['state']!='ready':return ''
    p=record['profile'];intro=''.join('<p>'+e(t)+'</p>' for t in p['intro'])
    ordered_events = sorted(record['events'], key=archive_event_key, reverse=True)
    events = ''.join(event_html(record, event) for event in ordered_events)
    sections='<p>声部：'+e('、'.join(p['sections']))+'</p>' if p['sections'] else ''
    official='<h3>本团公开入口</h3>'+source_html(p['officialLinks']) if p['officialLinks'] else ''
    title='公开资料与演出记录' if p.get('publicationBasis')=='public-source' else '乐团供稿与演出记录'
    summary=f'<p>{e(p["summary"])}</p>' if include_summary else ''
    edit=contribution_actions(p['orchestraSlug'])
    media_notes=media_notes_html(record)
    campus=f'<p><a href="{campus_events.ROUTE}?orchestra={e(p["orchestraSlug"])}#announced-campus-events">本团演出日历 ↗</a></p>' if any(event['date'] for event in record['events']) else ''
    if standalone:
        voices = ''.join(f'<li><strong>{e(name)}</strong></li>' for name in p['sections'])
        voices = (
            f'<h3>乐团声部</h3><ul class="orchestra-voices" aria-label="乐团声部">{voices}</ul>'
            if voices else ''
        )
        timeline = ''.join(
            f'<li><span class="orchestra-timeline-date">{event_time_html(event)}</span>'
            f'<h3><a href="#{e(event["id"])}">{e(event["title"])}</a></h3></li>'
            for event in ordered_events[:5]
        )
        timeline = (
            f'<aside class="orchestra-history" aria-labelledby="history-title">'
            f'<h2 id="history-title">近年记录</h2><ol>{timeline}</ol></aside>'
            if timeline else ''
        )
        story = (
            '<section class="shell orchestra-section" id="member-contribution" aria-labelledby="story-title">'
            '<div class="orchestra-story-grid"><article class="orchestra-story-copy">'
            f'<h2 id="story-title">乐团故事</h2>{summary}{intro}{voices}'
            f'<p class="orchestra-story-source"><a href="#sources" class="orchestra-inline-link">'
            f'文字与照片出处</a></p><p class="meta">'
            f'更新于 <time datetime="{p["updatedOn"]}">{p["updatedOn"]}</time></p></article>'
            f'{timeline}</div></section>'
        )
        performances = (
            f'<section class="shell orchestra-section orchestra-contribution" id="performances">'
            f'<div class="performance-index"><h2>历年演出与节目</h2>{campus}</div>{events}</section>'
            if events else ''
        )
        honors = ''.join(
            f'<article class="orchestra-honor"><p class="eyebrow">{e(honor["dateLabel"])}</p>'
            f'<h3>{e(honor["title"])}</h3><p>{e(honor["description"])}</p>'
            f'{source_html(honor["sourceLinks"])}</article>'
            for honor in p.get('honors', [])
        )
        honors = (
            f'<section class="shell orchestra-section" id="honors"><h2>获奖记录</h2>{honors}</section>'
            if honors else ''
        )
        videos = (
            f'<section class="shell orchestra-section" id="videos"><h2>演出回看与排练影像</h2>'
            f'{source_html(p["videoLinks"])}</section>' if p.get('videoLinks') else ''
        )
        sources = f'<section class="shell orchestra-section orchestra-contribution" id="sources"><h2>参与与来源</h2><p>{e(p["credit"])}</p>{media_notes}<h3>文字与演出出处</h3>{source_html(p["sourceLinks"])}{official}{edit}</section>'
        return story + performances + honors + gallery + videos + sources
    return f'<section class="shell orchestra-contribution" id="member-contribution"><h2>{title}</h2><p class="meta">{e(p["credit"])} · 更新于 <time datetime="{p["updatedOn"]}">{p["updatedOn"]}</time></p>{summary}{intro}{sections}{source_html(p["sourceLinks"])}{media_notes}{official}{edit}'+('<h2>本团演出与节目</h2>'+campus+events if events else '')+'</section>'

def build(api,records=None,known_slugs=()):
    records=publication_records() if records is None else records
    ready={s:r for s,r in records.items() if r['profile']['state']=='ready'}
    import orchestra_event_workbench
    editable={slug:record for slug,record in records.items() if slug in ready or slug in known_slugs}
    orchestra_event_workbench.build(api,editable)
    from performance_calendar import calendar_header, calendar_style
    intro = calendar_header(campus_events.ROUTE, '<p>校园演出　演出时间以举办地当地时间为准。</p>')
    calendar_records = {slug: record if slug in ready else {**record, 'events': []}
                        for slug, record in editable.items()}
    archive = []
    if known_slugs:
        import campus_repertoire
        legacy, programmes = campus_repertoire.collect(ROOT)
        for slug in known_slugs:
            if slug in legacy and slug not in calendar_records:
                calendar_records[slug] = {'profile': legacy[slug], 'events': []}
        archive = [row for row in programmes if row['orchestra'] in known_slugs and row['orchestra'] not in ready]
    intro += campus_events.announced(calendar_records, event_time_html, archive)
    intro += '<section class="shell" id="campus-archive"><h2>各团档案与资料补充</h2><ul>'
    for slug, record in calendar_records.items():
        name = e(record['profile']['name'])
        anchor = '#member-contribution' if slug in ready else ''
        intro += (f'<li><a href="/scores/orchestras/{slug}/{anchor}">{name}</a>'
                  f'<a href="{orchestra_event_workbench.ROUTE}?orchestra={slug}">整理本团演出资料 ↗</a></li>')
    intro += ('</ul><div class="actions"><a href="/scores/orchestras/submit/" class="button">提交本团资料</a>'
              '<a href="/scores/orchestras/contribution-guide.md">资料整理指南</a>'
              '<a href="/scores/repertoire-index/">按曲目查演出</a>'
              '<a href="/scores/en/#join" lang="en">English submissions</a></div>')
    if hasattr(api,'REPO'):
        campus_events.write_feeds(api.REPO,ready)
    api.output(campus_events.ROUTE,'各校演出与资料征集','查找各高校民族乐团的演出时间、场地与曲目，按团订阅并查看原始公告。',intro+'</section>',active='/scores/events/',styles=(asset_url(), calendar_style()),extra_script=campus_events.asset_url(ROOT))
    return ready
