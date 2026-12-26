#!/usr/bin/env python3
"""Build and conservatively refresh the official-source performance calendar.

Network is opt-in (--refresh). Only configured HTTPS hosts and bounded, one-level
listing links are read. A successful HTTP request alone never renews verification.
"""
from __future__ import annotations
import argparse
from datetime import date, datetime, timedelta, timezone
from hashlib import sha256
from html import escape
from html.parser import HTMLParser
import importlib.util
import json
from pathlib import Path
import re
import sys
import time
from urllib.error import HTTPError, URLError
from urllib.parse import parse_qsl, urlencode, urljoin, urlparse
from urllib.request import Request, build_opener, HTTPRedirectHandler
from urllib.robotparser import RobotFileParser

ROOT = Path(__file__).resolve().parent.parent
AREA = ROOT / 'scores/events'
ROUTE = '/scores/events/'
ARCHIVE_ROUTE = ROUTE + 'programmes/'
TZ = timezone(timedelta(hours=8))
AGENT = 'GuoyueCalendar'
UA = AGENT + '/1.0 (+https://taitai2025.github.io/scores/events/; weekly official metadata)'
VOID = {'area','base','br','col','embed','hr','img','input','link','meta','param','source','track','wbr'}
KEYWORDS = re.compile(r'民[族乐樂]|國樂|国乐|中樂|中乐|管弦|絲竹|丝竹|二胡|古箏|古筝|琵琶|唢呐|嗩吶|胡琴')
HKCO_SCHEDULE_CHANGE = re.compile(
    r'(?:音[樂乐][會会]|演出|[節节]目|[場场]次)\s*(?:(?:因[^。！？；]{1,18}|已|[將将]|[確确]定)\s*)?'
    r'(?:取消|延期|改期|停演)(?![規规][則则]|[須须]知)'
)
HKCO_SESSION_CHANGE = re.compile(r'[（(]\s*(?:已)?(?:取消|延期|改期|停演)\s*[）)]')
CITY_VENUES = {
    '国家大剧院': '北京', '北京大学': '北京', '讲堂观众厅': '北京', '北京艺术中心': '北京',
    '香港': '香港', '荃灣': '香港', '荃湾': '香港', '臺北': '台北', '台北': '台北',
    '澳门': '澳门', '澳門': '澳门', '伦敦人': '澳门', '盛京': '沈阳',
    '江苏大剧院': '南京', '上海': '上海', '海心剧院': '上海', '苏州': '苏州', '蘇州': '苏州',
    '广州': '广州', '深圳': '深圳', '成都': '成都', '重庆': '重庆', '天津': '天津',
    '杭州': '杭州', '武汉': '武汉', '西安': '西安', '宁波': '宁波', '长沙': '长沙',
    '乌鲁木齐': '乌鲁木齐', '新疆艺术剧院剧场': '乌鲁木齐', '伊犁大剧院': '伊宁',
    '大东文化艺术中心': '高雄', '卫武营音乐厅': '高雄', '沙田大会堂演奏厅': '香港',
    '郑州大学': '郑州', '星海音乐厅': '广州', '屏東演藝廳': '屏东',
}

def read_json(path):
    return json.loads(Path(path).read_text(encoding='utf-8'))

def write_json(path, data):
    Path(path).parent.mkdir(parents=True, exist_ok=True)
    Path(path).write_text(json.dumps(data, ensure_ascii=False, indent=2) + '\n', encoding='utf-8', newline='\n')

def clean(value):
    return re.sub(r'\s+', ' ', value).strip()

class Node:
    def __init__(self, tag='', attrs=()):
        self.tag, self.attrs, self.children = tag, dict(attrs), []
    def has(self, name):
        return name in self.attrs.get('class','').split()
    def walk(self):
        yield self
        for child in self.children:
            if isinstance(child, Node):
                yield from child.walk()
    def find(self, pred):
        return next((n for n in self.walk() if pred(n)), None)
    def text(self):
        if self.tag in {'script','style','noscript'}:
            return ''
        return clean(' '.join(c.text() if isinstance(c, Node) else c for c in self.children))

class Document(HTMLParser):
    def __init__(self, html):
        super().__init__(convert_charrefs=True)
        self.root = Node(); self.stack = [self.root]; self.feed(html)
    def handle_starttag(self, tag, attrs):
        n = Node(tag,attrs); self.stack[-1].children.append(n)
        if tag not in VOID:
            self.stack.append(n)
    def handle_startendtag(self, tag, attrs):
        self.stack[-1].children.append(Node(tag,attrs))
    def handle_endtag(self, tag):
        for i in range(len(self.stack)-1,0,-1):
            if self.stack[i].tag == tag:
                self.stack = self.stack[:i]; return
    def handle_data(self, value):
        self.stack[-1].children.append(value)

def text_of(root, cls=None, tag=None):
    n = root.find(lambda n: (not cls or n.has(cls)) and (not tag or n.tag == tag))
    return n.text() if n else ''

def parse_dates(value):
    """Only complete, explicit Gregorian dates with start times; never infer a year.

    Handles the official Chinese formats, including HKCO's 12-hour suffix and
    explicitly written same-month day lists (e.g. 12月4日、5日，每晚19:00).
    Does not expand an ambiguous date range or infer an end time.
    """
    value = value.replace('：', ':')
    day_list = re.compile(r'(20\d{2})年(\d{1,2})月(\d{1,2})日((?:\s*[、,，]\s*\d{1,2}日)+)[，,\s]*每晚(\d{1,2}):(\d{2})')
    found = []
    for m in day_list.finditer(value):
        days = [int(m[3]), *(int(x) for x in re.findall(r'(\d{1,2})日',m[4]))]
        for d in days:
            found.append(datetime(int(m[1]),int(m[2]),d,int(m[5]),int(m[6]),tzinfo=TZ).isoformat(timespec='minutes'))
    pattern = re.compile(r'(20\d{2})\s*[年/.-]\s*(\d{1,2})\s*[月/.-]\s*(\d{1,2})\s*日?\s*(?:[（(][^）)]{0,14}[）)])?\s*(上午|中午|下午|晚上|晚間|晚间)?\s*(\d{1,2})\s*:\s*(\d{2})\s*(am|pm)?',re.I)
    for m in pattern.finditer(value):
        hour = int(m[5]); marker = (m[4] or '') + (m[7] or '').lower()
        if ('pm' in marker or marker.startswith(('下午','晚上','晚間','晚间'))) and hour < 12:
            hour += 12
        if ('am' in marker or marker == '上午') and hour == 12:
            hour = 0
        try:
            found.append(datetime(int(m[1]),int(m[2]),int(m[3]),hour,int(m[6]),tzinfo=TZ).isoformat(timespec='minutes'))
        except ValueError:
            continue
    return sorted(set(found))

def hkco_starts(value):
    """A second show may share the printed date, e.g. 下午3:00、晚上8:00.

    Only the venue's schedule field uses this shorthand. An end time or an
    unqualified hour must never be promoted to another calendar appointment.
    """
    same_day = re.compile(
        r'(?P<day>20\d{2}年\s*\d{1,2}月\s*\d{1,2}日)'
        r'(?P<first>\s*(?:[（(][^）)]{0,14}[）)])?\s*(?:上午|中午|下午|晚上|晚間)?'
        r'\s*\d{1,2}\s*:\s*\d{2}(?:\s*[ap]m)?)'
        r'(?P<rest>(?:\s*、\s*(?:上午|下午|晚上|晚間)\s*\d{1,2}\s*:\s*\d{2}(?:\s*[ap]m)?)+)',
        re.I,
    )
    def expand(match):
        return match['day'] + match['first'] + match['rest'].replace('、', ' ' + match['day'])
    return parse_dates(same_day.sub(expand, value.replace('：', ':')))

def city_for(venue):
    return next((city for token,city in CITY_VENUES.items() if token in venue), '')

def programme_digest(blocks):
    payload = json.dumps([block.text() for block in blocks], ensure_ascii=False,
                         separators=(',', ':')).encode('utf-8')
    return sha256(payload).hexdigest()


def kaohsiung_programme(root):
    main = root.find(lambda node: node.tag == 'main' and node.has('page-content'))
    if not main:
        return '', '', '', []
    title = text_of(main, tag='h1', cls='pagetitle')
    meta = main.find(lambda node: node.has('post-meta'))
    article = main.find(lambda node: node.tag == 'article' and node.has('standard-post'))
    if not meta or not article:
        return '', '', '', []
    body = article.find(lambda node: node.tag == 'div' and node.has('content') and node.has('pb--50'))
    venue = re.fullmatch(r'地[點点]\s*[:：]\s*(.+)', text_of(meta, 'post-category'))
    if not body or not venue:
        return '', '', '', []
    return title, text_of(meta, 'post-date'), venue[1], [body]


def lcsd_programme(root):
    main = root.find(lambda node: node.tag == 'main' and node.has('school_prog_inside')
                     and node.attrs.get('id') == 'main')
    if not main:
        return '', '', '', []
    title = text_of(main, tag='h2', cls='title')
    schedule = main.find(lambda node: node.tag == 'table')
    tabs = main.find(lambda node: node.has('training-nav-form') and node.has('content-tab'))
    if not schedule or not tabs:
        return '', '', '', []
    if HKCO_SCHEDULE_CHANGE.search(schedule.text()):
        raise ValueError('Official programme notice requires schedule review')
    date_and_venue = text_of(schedule, tag='strong')
    content = re.fullmatch(
        r'(\d{1,2}月\d{1,2}日\s*[（(]星期[一二三四五六日][）)]\s*'
        r'(?:上午|下午|晚上)\s*\d{1,2}[时時]\d{1,2}分)\s+(.+)', date_and_venue,
    )
    details = [node for node in tabs.walk() if node.has('detail')]
    if not content or len(details) != 4:
        return '', '', '', []
    return title, content[1], content[2], [details[1], details[3]]


def lcsd_start(text, title, url):
    year = re.match(r'^(20\d{2})', title)
    path = re.fullmatch(
        r'/sc/mo/activities/traineesevents/musicnconcert/(20\d{2})YCO\.html',
        urlparse(url).path,
    )
    schedule = re.fullmatch(
        r'(\d{1,2})月(\d{1,2})日\s*[（(]星期([一二三四五六日])[）)]\s*'
        r'(上午|下午|晚上)\s*(\d{1,2})[时時](\d{1,2})分', text,
    )
    if not year or not path or year[1] != path[1] or not schedule:
        return []
    hour = int(schedule[5])
    if not 1 <= hour <= 12:
        return []
    start = datetime(int(year[1]), int(schedule[1]), int(schedule[2]),
                     hour % 12 + (0 if schedule[4] == '上午' else 12), int(schedule[6]), tzinfo=TZ)
    if '一二三四五六日'[start.weekday()] != schedule[3]:
        return []
    return [start.isoformat(timespec='minutes')]


def parse_official(html, source):
    """Extract a small factual record from a supported official detail template."""
    root = Document(html).root
    adapter = source['adapter']; title = source_title = venue = body = ''; starts = []
    performer=source.get('performer','');kind=source.get('kind','民族管弦乐')
    if adapter == 'hkco':
        title_node=root.find(lambda n:n.attrs.get('id')=='ctitle')
        title = text_of(title_node,tag='h1') if title_node else ''
        fields = {}
        for n in root.walk():
            if n.has('concerts-detail-blk'):
                fields[text_of(n,'cd-field')] = text_of(n,'cd-detail')
        date_text = fields.get('日期/時間','')
        venue = fields.get('地點','')
        starts = hkco_starts(date_text)
        body = title + ' ' + date_text + ' ' + venue
        notes = ' '.join(fields.get(label, '') for label in ('備註', '备注'))
        if HKCO_SCHEDULE_CHANGE.search(notes) or HKCO_SESSION_CHANGE.search(date_text):
            raise ValueError('Official programme notice requires schedule review')
        conductor = fields.get('指揮', '')
        if performer and re.fullmatch(r'[\u3400-\u9fff·]{2,10}', conductor):
            performer += '，' + conductor + '指挥'
        if '重奏' in notes or '小組音樂會' in notes:
            kind='民族室内乐'
        if '籌款晚會' in title:
            kind='国乐舞台与跨界'
        if not city_for(venue):  # This calendar is national, not an overseas-tour feed.
            return None
    elif adapter == 'cnto':
        title = text_of(root,'dabiaoti')
        source_title=title
        n = root.find(lambda n:n.has('article')); body = n.text() if n else ''
        concise=re.search(r'曲目单\s*([^。]{2,90}音乐会)\s*时间[:：]',body)
        if concise:
            title=concise[1]
        venues = [re.sub(r'^演出地点[:：]\s*','',n.text()) for n in root.walk() if n.has('dd')]
        venues = list(dict.fromkeys(v for v in venues if v))
        if len(venues) != 1:
            return None
        venue = venues[0]
        # Full explicit schedule after 时间; old biographical dates are excluded.
        schedules = re.findall(r'时间[:：]\s*(.{1,100})',body)
        starts = sorted(set(s for value in schedules for s in parse_dates(value)))
    elif adapter == 'pku':
        n = root.find(lambda n:'data-activitydate' in n.attrs)
        if not n:
            return None
        title = n.text(); starts = parse_dates(n.attrs['data-activitydate'])
        summary = text_of(root,'sumBox'); body = summary
        m = re.search(r'地点[:：]\s*(.*?)(?=\s+(?:校内|校外|票价|购票)|$)',summary)
        venue = '北京大学百周年纪念讲堂·' + m[1].strip() if m else ''
        performers=[n.text() for n in root.walk() if n.tag=='p' and re.fullmatch(r'演出[:：]\s*[^。]{2,45}',n.text())]
        if performers:
            performer=re.sub(r'^演出[:：]\s*','',performers[0])
        if not KEYWORDS.search(title):
            return None
    elif adapter == 'tco-programme':
        # A reviewed detail page can contain multiple performances plus
        # ticket-sale times or an earlier pre-concert talk. Reverify only
        # an unchanged programme, using the schedule above the price list.
        page = root.find(lambda n:n.has('page-content'))
        essay = page.find(lambda n:n.has('essay')) if page else None
        if not essay:
            return None
        source_title = text_of(page,'title')
        body = essay.text()
        schedule, marker, _ = body.partition('票價')
        if (source_title != source['sourceTitle'] or not marker
                or programme_digest([essay]) != source['approvedProgrammeSha256']
                or re.search(r'取消|延期|改期|停演|暫停', source_title + body)):
            return None
        title, venue = source['title'], source['venue']
        if not schedule.rstrip().endswith(venue):
            return None
        starts = parse_dates(schedule)
    elif adapter == 'tco':
        n = root.find(lambda n:n.has('page-content'))
        if not n:
            return None
        title = text_of(n,'title'); body = text_of(n,'essay')
        title = re.sub(r'^\d{8}(?:-\d{1,2})?','',title)
        if re.search(r'少年|青少|市民國樂團|招生|研習',title):
            return None
        starts = parse_dates(body.split('票價')[0])
        m = re.search(r'(臺北[^。]{1,35}(?:廳|院)|台北[^。]{1,35}(?:厅|院))\s*票價',body)
        venue = m[1] if m else ''
    elif adapter in ('kpcaf', 'lcsd-music-office'):
        extractor = kaohsiung_programme if adapter == 'kpcaf' else lcsd_programme
        source_title, schedule, source_venue, details = extractor(root)
        if (source_title != source['sourceTitle'] or source_venue != source['sourceVenue']
                or not details):
            return None
        if programme_digest(details) != source['approvedProgrammeSha256']:
            raise ValueError('Official programme or performer wording changed; review before renewing verification')
        title, venue = source['title'], source['venue']
        starts = (parse_dates(schedule) if adapter == 'kpcaf'
                  else lcsd_start(schedule, source_title, source['url']))
        if len(starts) != 1:
            return None
    elif adapter == 'pinned':
        body = root.text()
        # Pinned public posts must keep the exact title/venue/date anchors.
        if not all(clean(t) in body for t in source['anchors']):
            return None
        title, venue = source['title'], source['venue']
        if source.get('dateSection'):
            m = re.search(source['dateSection'],body)
            if not m:
                return None
            starts = parse_dates(m[1])
        else:
            starts = parse_dates(body)
    else:
        raise ValueError('Unknown official adapter: ' + adapter)
    if not title or not venue or not starts or not city_for(venue) or re.search(r'取消|延期|暫停|暂停|改期',title):
        return None
    if len(title)>200 or len(venue)>100 or len(starts)>30:
        raise ValueError('Unexpected record dimensions; review the official template')
    return {'title':title, 'sourceTitle':source_title or title, 'venue':venue, 'city':city_for(venue), 'starts':starts,
            'performer':performer, 'kind':kind,
            'evidence':clean((' / '.join(starts)) + ' · ' + venue)[:700]}

def discover(html, source):
    """One listing page only, exact configured paths, capped detail reads."""
    root = Document(html).root; result = []
    for n in root.walk():
        if n.tag != 'a' or not n.attrs.get('href'):
            continue
        url = urljoin(source['url'],n.attrs['href']).split('#')[0]
        if urlparse(url).hostname != urlparse(source['url']).hostname:
            continue
        if not re.search(source['detailPattern'],url):
            continue
        label = n.text()
        if source['adapter']=='pku':
            # On this template the booking button has no title; its parent listing
            # container is parsed separately below instead of scanning the body.
            continue
        if source['adapter']=='tco' and (not KEYWORDS.search(label) or re.search(r'少年|青少|市民|招生',label)):
            continue
        if url not in result:
            result.append(url)
    if source['adapter']=='pku':
        for n in root.walk():
            if n.has('infoBox') and KEYWORDS.search(text_of(n,'title')):
                a=n.find(lambda x:x.tag=='a' and bool(x.attrs.get('href')))
                if a:
                    url=urljoin(source['url'],a.attrs['href'])
                    if re.search(source['detailPattern'],url) and url not in result:
                        result.append(url)
    return result[:source.get('maxDetails',8)]

class CalendarRedirects(HTTPRedirectHandler):
    def __init__(self, host):
        self.host=host
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        if req.get_method() != 'GET':
            raise ValueError('The fixed venue programme request may not redirect')
        p=urlparse(newurl)
        if p.scheme!='https' or p.hostname!=self.host or p.username or p.password:
            raise ValueError('Redirect outside the configured official host')
        return super().redirect_request(req,fp,code,msg,headers,newurl)

class OfficialFetcher:
    def __init__(self):
        self.robots={}; self.last_request={}; self.cache={}; self.requests=0
    def _get(self,url,host, *, form=None, extra_headers=None):
        if self.requests>=80:
            raise ValueError('Request budget reached')
        wait=1.1-(time.monotonic()-self.last_request.get(host,0))
        if wait>0:
            time.sleep(wait)
        self.requests+=1; self.last_request[host]=time.monotonic()
        accept = 'application/json' if form is not None else 'text/html,text/plain;q=0.9'
        headers = {'User-Agent':UA, 'Accept':accept, **(extra_headers or {})}
        request = Request(url, data=form, headers=headers)
        with build_opener(CalendarRedirects(host)).open(request,timeout=15) as response:
            raw=response.read(2_000_001)
            if len(raw)>2_000_000:
                raise ValueError('Official response exceeds 2 MB budget')
            kind=response.headers.get_content_type()
            allowed = ('application/json','text/plain') if form is not None else ('text/html','text/plain','application/xhtml+xml')
            if kind not in allowed:
                raise ValueError('Unexpected official response type: '+kind)
            encoding=response.headers.get_content_charset() or 'utf-8'
            return raw.decode(encoding,errors='replace'),sha256(raw).hexdigest()
    def _approved_host(self,url):
        p=urlparse(url); host=p.hostname
        if p.scheme!='https' or not host or p.username or p.password:
            raise ValueError('Only configured public HTTPS sources are permitted')
        if host not in self.robots:
            robots_url=f'https://{host}/robots.txt'
            try:
                body,_=self._get(robots_url,host)
                rp=RobotFileParser();rp.parse(body.splitlines())
            except HTTPError as e:
                if e.code not in (404,410):
                    raise ValueError(f'Cannot confirm robots policy ({e.code}); deferred') from e
                rp=RobotFileParser();rp.parse([])
            self.robots[host]=rp
        rp=self.robots[host]
        if not rp.can_fetch(AGENT,url):
            raise ValueError('robots.txt does not permit this fetch')
        delay=rp.crawl_delay(AGENT) or rp.crawl_delay('*') or 1
        if delay>10:
            raise ValueError('robots crawl delay exceeds this small job budget; manual review')
        wait=delay-(time.monotonic()-self.last_request.get(host,0))
        if wait>0:
            time.sleep(wait)
        return host

    def get(self, url):
        if url not in self.cache:
            self.cache[url] = self._get(url, self._approved_host(url))
        return self.cache[url]

    def regional_post(self, source):
        entry = approved_regional_identity(source)
        if not entry:
            raise ValueError('The venue programme API is only used for approved Xinghai programme IDs')
        key = XINGHAI_DETAIL, entry
        if key not in self.cache:
            body = urlencode({'programId':entry}).encode('ascii')
            headers = {'Content-Type':'application/x-www-form-urlencoded', 'cmpappkey':'XHwebsite',
                       'sourcepage':'/xinghaiconcert/index.html#/ticket/list'}
            self.cache[key] = self._get(XINGHAI_DETAIL, self._approved_host(XINGHAI_DETAIL), form=body, extra_headers=headers)
        return self.cache[key]

XINGHAI_HOST = 'www.concerthall.com.cn'
XINGHAI_DETAIL = f'https://{XINGHAI_HOST}/thvendor/ticket/program/getProgramById.xhtml'
XINGHAI_PAGE = f'https://{XINGHAI_HOST}/xinghaiconcert/index.html#/ticket/detail/'
SHENZHEN_HOST = 'www.szyyt.com'
SHENZHEN_PAGE = f'https://{SHENZHEN_HOST}/public/afternoon_'
TAIPEI_PERFORMANCE = 'https://event.culture.tw/mocweb/reg/NCFTA/Detail.init.ctr?actId=65113'
TAOYUAN_PERFORMANCES = {
    'https://tyuco.taoyuancf.org.tw/Event/Detail/451',
    'https://tyuco.taoyuancf.org.tw/Event/Detail/452',
}


def approved_regional_identity(source):
    if source.get('adapter') == 'xinghai-known':
        entry = source.get('programId', '')
        if (isinstance(entry, str) and re.fullmatch(r'[1-9]\d{0,8}', entry)
                and source['url'] == XINGHAI_PAGE + entry and source.get('entries') == [entry]):
            return entry
    elif source.get('adapter') == 'shenzhen-known':
        if re.fullmatch(re.escape(SHENZHEN_PAGE) + r'[1-9]\d{0,19}\.html', source['url']) and not source.get('entries'):
            return ''
    elif source.get('adapter') == 'taipei-known':
        if source['url'] == TAIPEI_PERFORMANCE and not source.get('entries'):
            return ''
    elif source.get('adapter') == 'taoyuan-known':
        if source['url'] in TAOYUAN_PERFORMANCES and not source.get('entries'):
            return ''
    raise ValueError('Official programme identifier or page is outside the configured source scope')


def taipei_observation(document):
    group = document.find(lambda node: node.has('programDetailGroup'))
    schedules = [node for node in group.walk() if node.has('programCardRow_1')] if group else []
    if len(schedules) != 1:
        raise ValueError('Official page no longer has exactly one performance schedule')
    metadata = schedules[0]
    title_boxes = [node for node in metadata.walk() if node.has('programTitleList')]
    title_box = title_boxes[0] if len(title_boxes) == 1 else None
    location = group.find(lambda node: node.has('programicon_05')) if group else None
    accordion = group.find(lambda node: node.attrs.get('id') == 'collapseOne') if group else None
    programme = accordion.find(lambda node: node.has('html')) if accordion else None
    if not title_box or not location or not programme:
        raise ValueError('Official page has no clearly identified performance, venue or programme')
    entries = [child for child in title_box.children if isinstance(child, Node)
               and child.tag == 'div' and child.find(lambda part: part.has('t_r'))]
    if len(entries) != 1:
        raise ValueError('Official page no longer has one titled performance slot')
    item = entries[0]
    intervals = [child.text() for child in item.walk() if child.has('t_r')]
    if len(intervals) != 1:
        raise ValueError('Official page no longer provides a single start interval')
    interval = intervals[0]
    title = clean(item.text().removesuffix(interval))
    venue = re.sub(r'^場\s*地\s*[:：]?\s*', '', location.text())
    # The schedule row contains both start and end. Only the first instant is an opening.
    start = re.split(r'[~～]', interval, maxsplit=1)[0]
    if not re.fullmatch(r'20\d{2}/\d{2}/\d{2}\s+\d{1,2}:\d{2}', start.strip()):
        raise ValueError('Official event has no unambiguous opening time')
    return title, venue, parse_dates(start), [programme]


def taoyuan_observation(document):
    performance = document.find(lambda node: node.tag == 'section' and node.has('section1500')
                                and node.find(lambda child: child.has('stickyInfo')))
    metadata = performance.find(lambda node: node.has('stickyInfo')) if performance else None
    programme = performance.find(lambda node: node.has('editor')) if performance else None
    if not metadata or not programme:
        raise ValueError('Official page has no clearly identified schedule and programme')
    date_and_time = re.fullmatch(r'(20\d{2}\.\d{2}\.\d{2})\s+[一二三四五六日天]\s+(\d{1,2}:\d{2})',
                                 text_of(metadata, 'date'))
    if not date_and_time:
        raise ValueError('Official event has no unambiguous opening time')
    title = text_of(performance, tag='h2')
    venue = text_of(metadata, cls='place', tag='div')
    venue = re.sub(r'^場地\s*[:：]?\s*', '', venue)
    return title, venue, parse_dates(' '.join(date_and_time.groups())), [programme]


def regional_observation(body, source):
    entry = approved_regional_identity(source)
    adapter = source['adapter']
    if adapter == 'taipei-known':
        title, venue, starts, details = taipei_observation(Document(body).root)
    elif adapter == 'taoyuan-known':
        title, venue, starts, details = taoyuan_observation(Document(body).root)
    elif entry:
        response = json.loads(body)
        if response.get('success') is not True or response.get('errcode') != '0000':
            raise ValueError('Venue API did not return a public performance')
        item = response['data']
        if str(item.get('id')) != entry:
            raise ValueError('Official response does not match the configured programme identifier')
        if (item.get('status'), item.get('releaseFlag'), item.get('closed')) != ('Y','Y','N'):
            raise ValueError('Official programme status is no longer the approved public performance')
        title = clean(item['fullCnName'])
        venue = clean(item['stadiumName']) + '·' + clean(item['venueName'])
        if not venue.startswith('星海音乐厅·') or len(venue) < 8:
            raise ValueError('Official response no longer identifies the approved venue')
        starts = parse_dates(item['startTime'])
        details = [Document(item['showContent']).root, Document(item.get('visitingNotice') or '').root]
    else:
        document = Document(body).root
        show = document.find(lambda node: node.has('performanceShow'))
        metadata = show.find(lambda node: node.has('msgList')) if show else None
        programme = document.find(lambda node: node.has('tabContent2') and node.has('content'))
        if not metadata or not programme or not programme.text():
            raise ValueError('No official programme and schedule containers in the venue page')
        fields = {}
        for row in metadata.walk():
            if row.tag == 'li' and (match := re.fullmatch(r'(演出|主办|时间|地点|票价)\s*[:：]\s*(.+)', row.text())):
                if match[1] in fields:
                    raise ValueError('Official presentation lists more than one schedule or venue field')
                fields[match[1]] = match[2]
        title = text_of(show, tag='h1') or text_of(show, tag='h2') or text_of(document, tag='title')
        venue = fields.get('地点', '')
        if not venue.startswith('深圳音乐厅'):
            raise ValueError('Official response no longer identifies the approved venue')
        starts = parse_dates(fields.get('时间', ''))
        details = [metadata, programme]
    if not 0 < len(title) <= 200 or not 0 < len(venue) <= 100 or len(starts) != 1 or not details[0].text():
        raise ValueError('Official programme no longer provides one clear start, title, venue and detail block')
    status = ' '.join([title, details[-1].text()])
    if HKCO_SCHEDULE_CHANGE.search(status) or HKCO_SESSION_CHANGE.search(status):
        raise ValueError('Official notice contains a possible cancellation or schedule change')
    return {'title':title, 'venue':venue, 'starts':starts, 'programmeSha256':programme_digest(details)}


def recheck_regional(source, prior, report, fetch, post, now, cutoff):
    if prior is None:
        raise ValueError('A regional recheck must refer to one previously published programme')
    if not future_starts(prior, cutoff):
        report['state'] = 'no-verified-upcoming-record'
        return prior
    record = {**prior, 'lastAttemptAt':now, 'reviewState':'needs-review'}
    try:
        entry = approved_regional_identity(source)
        body, digest = post(source) if entry else fetch(source['url'])
        observed = regional_observation(body,source)
        approved = {key:prior[key] for key in ('title','venue','starts')}
        approved['programmeSha256'] = source['approvedProgrammeSha256']
        changes = [key for key in approved if approved[key] != observed[key]]
        if changes:
            report['state'] = 'source-changed'
            report['proposal'] = {'eventId':prior['id'], 'changedFields':changes,
                                  'approved':approved, 'observed':observed, 'sourceSha256':digest}
            return record
        report['state'] = 'ok'
        report['eventsVerified'] = 1
        return {**record,'verifiedAt':now,'reviewState':'source-verified','sourceSha256':digest}
    except (OSError, ValueError, TypeError, KeyError, AttributeError) as error:
        report['state'] = 'unavailable'
        report['errors'].append({'url':source['url'],'reason':str(error)[:250]})
        return record


def record_id(url, entry=''):
    key = url + '#' + entry if entry else url
    return 'event-'+sha256(key.encode()).hexdigest()[:14]

def source_key(url):
    def canonical_query(query):
        return tuple(sorted(parse_qsl(query, keep_blank_values=True), key=lambda item: item[0]))

    parsed = urlparse(url)
    # A theatre may use a fragment as its route, while ordinary section links point to the same notice.
    route = urlparse(parsed.fragment) if parsed.fragment.startswith('/') else None
    route_key = (route.path, canonical_query(route.query)) if route else None
    return parsed.scheme.lower(), parsed.netloc.lower(), parsed.path, canonical_query(parsed.query), route_key

def event_source_key(row):
    return source_key(row['sourceUrl']), row.get('sourceEntry', '')

def future_starts(row, cutoff):
    return [start for value in row['starts'] if (start := datetime.fromisoformat(value)) > cutoff]


def carry_session_revisions(before, current, cutoff):
    previous_starts = before.get('starts', [])
    new_starts = current['starts']
    existing = before.get('sessionRevisions', {})
    revisions = {start: existing[start] for start in new_starts if start in existing}
    if len(previous_starts) == len(new_starts) == 1:
        old, new = previous_starts[0], new_starts[0]
        if (old != new and old[:10] == new[:10] and datetime.fromisoformat(old) > cutoff
                and all(before.get(key) == current.get(key) for key in ('title', 'venue'))):
            prior = existing.get(old, {})
            revisions[new] = {'uidStart': prior.get('uidStart', old),
                              'sequence': prior.get('sequence', 0) + 1}
    return revisions


def update_records(previous, sources, fetch, now, *, post=None):
    """Keep last good facts on errors; never promote a failed read to fresh."""
    cutoff = snapshot_time(now)
    latest_new_day = (cutoff + timedelta(days=180)).date()
    old={event_source_key(row):row.copy() for row in previous.get('events',[])}
    records=dict(old); report=[]; checked_urls=set()
    # A listing can rediscover an individually checked programme. Give the
    # specific source priority, including cases checked against two notices.
    assigned = {source_key(s['url']) for s in sources if s['mode'] != 'discover'}
    for source in sources:
        source_report={'id':source['id'],'url':source['url'],'mode':source['mode'],'checkedAt':now,'eventsVerified':0,'errors':[]}
        if source['mode'] == 'recheck':
            entry = approved_regional_identity(source)
            key = (source_key(source['url']), entry)
            records[key] = recheck_regional(source, old.get(key), source_report, fetch, post, now, cutoff)
            report.append(source_report)
            continue
        if source['mode']=='manual':
            manually_verified=[row for row in old.values() if row['sourceId']==source['id']]
            if manually_verified:
                source_report['checkedAt'] = max(
                    (row['verifiedAt'] for row in manually_verified), key=snapshot_time,
                )
                source_report['eventsVerified'] = sum(
                    bool(future_starts(row, cutoff)) and not needs_review(row, cutoff.date())
                    for row in manually_verified
                )
            else:
                source_report.pop('checkedAt')
            source_report['state']='manual-only';report.append(source_report);continue
        try:
            html,_=fetch(source['url'])
            urls=discover(html,source) if source['mode']=='discover' else [source['url']]
            # Recheck earlier retained detail URLs even if they leave the first page.
            urls += [row['sourceUrl'] for row in old.values()
                     if row['sourceId'] == source['id'] and future_starts(row, cutoff)]
            by_source={source_key(url):url for url in urls}
            source_report['detailCount']=len(by_source)
            for url in list(by_source.values())[:source.get('maxDetails',8)+8]:
                key=(source_key(url),'')
                if key in checked_urls or (source['mode']=='discover' and key[0] in assigned):
                    continue
                checked_urls.add(key)
                try:
                    html,digest=fetch(url)
                    parsed=parse_official(html,source)
                    if not parsed:
                        raise ValueError('No unambiguous title, full start date/time, domestic venue record; needs review')
                    upcoming = future_starts(parsed, cutoff)
                    if not upcoming:
                        if key in old and future_starts(old[key], cutoff):
                            raise ValueError('Official schedule no longer has future sessions; review the previous dates')
                        continue
                    if key not in old and all(start.astimezone(TZ).date() > latest_new_day for start in upcoming):
                        continue
                    before=old.get(key,{})
                    item={**parsed,'id':before.get('id',record_id(url)),'sourceId':source['id'],'sourceName':source['name'],'sourceUrl':before.get('sourceUrl',url),
                          'firstVerifiedAt':before.get('firstVerifiedAt',now),'verifiedAt':now,'lastAttemptAt':now,
                          'verificationMethod':'official-page-parser','sourceSha256':digest,'reviewState':'source-verified'}
                    if 'sourceChannel' not in item and before.get('sourceChannel'):
                        item['sourceChannel'] = before['sourceChannel']
                    revisions = carry_session_revisions(before, item, cutoff)
                    previous_starts = set(before.get('starts', []))
                    observed_starts = set(item['starts'])
                    removed = previous_starts - observed_starts
                    added = observed_starts - previous_starts
                    losing_future = any(datetime.fromisoformat(start) > cutoff for start in removed)
                    mapped_single_reschedule = len(removed) == len(added) == 1 and added <= revisions.keys()
                    replaced_schedule = bool(added and not (previous_starts & observed_starts))
                    if removed and (replaced_schedule or losing_future) and not mapped_single_reschedule:
                        source_report.setdefault('scheduleReview', []).append({
                            'eventId': before['id'], 'approvedStarts': before['starts'], 'observedStarts': item['starts'],
                            'sourceSha256': digest,
                        })
                        records[key] = {**before, 'lastAttemptAt': now, 'reviewState': 'needs-review'}
                        continue
                    if removed and not losing_future:
                        # Some venues remove past showtimes while another date is still on sale.
                        item['starts'] = sorted(set(item['starts']) | removed)
                        revisions = carry_session_revisions(before, item, cutoff)
                    # Curated summaries still apply when the official programme identity and schedule match.
                    if all(before.get(key) == item.get(key) for key in ('title', 'venue', 'starts')):
                        for field in ('summary', 'programmeHighlights'):
                            if before.get(field):
                                item[field] = before[field]
                    if revisions:
                        item['sessionRevisions'] = revisions
                    records[key]=item;source_report['eventsVerified']+=1
                except Exception as e:
                    source_report['errors'].append({'url':url,'reason':str(e)[:250]})
                    if key in records and future_starts(records[key], cutoff):
                        records[key]['lastAttemptAt']=now
                        records[key]['reviewState']='needs-review'
            if source_report.get('scheduleReview'):
                source_report['state'] = 'source-changed'
            else:
                source_report['state'] = 'ok' if source_report['eventsVerified'] else 'no-verified-upcoming-record'
        except Exception as e:
            source_report['state']='unavailable';source_report['errors'].append({'url':source['url'],'reason':str(e)[:250]})
            for r in records.values():
                if r['sourceId']==source['id'] and future_starts(r, cutoff):
                    r['lastAttemptAt']=now;r['reviewState']='needs-review'
        report.append(source_report)
    for source_report in report:
        source_report['pastArchived'] = sum(
            row['sourceId'] == source_report['id'] and not future_starts(row, cutoff)
            for row in records.values()
        )
    # Archive old records in data, while generated pages/exports show future dates.
    result={**previous,'schemaVersion':1,'lastRefreshAttemptAt':now,'events':sorted(records.values(),key=lambda r:(r['starts'][0],r['city'],r['id'])),'sources':report}
    return result

def validate(data, sources):
    descriptors={s['id']:s for s in sources};seen=set();seen_sources=set()
    assert len(descriptors) == len(sources), 'duplicate calendar source identifier'
    for descriptor in sources:
        if descriptor['mode'] == 'recheck':
            approved_regional_identity(descriptor)
            assert re.fullmatch(r'[0-9a-f]{64}', descriptor['approvedProgrammeSha256']), 'missing approved programme digest'
            matches = [row for row in data['events'] if row['sourceId'] == descriptor['id']]
            assert len(matches) == 1, 'a recheck must refer to one already published programme'
            assert matches[0].get('sourceEntry','') == approved_regional_identity(descriptor), 'recheck programme identifier mismatch'
    for row in data['events']:
        assert row['id'] not in seen,'duplicate event ID';seen.add(row['id'])
        assert row['sourceId'] in descriptors,'unknown source'
        source=descriptors[row['sourceId']]
        assert urlparse(row['sourceUrl']).hostname==urlparse(source['url']).hostname,'source host mismatch'
        assert (re.search(source['detailPattern'],row['sourceUrl']) if source['mode']=='discover' else row['sourceUrl']==source['url']),'source path outside the configured official scope'
        assert row['sourceUrl'].startswith('https://')
        entry=row.get('sourceEntry','')
        if source.get('entries') or entry:
            assert source['mode'] in ('manual','recheck') and entry in source.get('entries',[]),'unknown program on a shared source'
            method=source.get('entryEvidence','official-poster-manual')
            assert method in ('official-poster-manual','official-page-manual'),'unsupported evidence for a shared source'
            assert row['verificationMethod']==method and re.fullmatch(r'[0-9a-f]{64}',row['sourceSha256']),'shared program needs a verified organizer announcement'
        key=event_source_key(row)
        assert key not in seen_sources,'duplicate official event source';seen_sources.add(key)
        if check := row.get('scheduleCheck'):
            target = urlparse(check['url'])
            assert target.scheme == 'https' and target.hostname and not target.username and not target.password
            assert check['name'].strip()
        assert row['reviewState'] in ('source-verified','needs-review')
        assert row.get('sourceChannel','organizer') in ('organizer','ticketing'),'invalid show source channel'
        assert row['title'] and row['venue'] and row['city'] and row['starts']
        highlights=row.get('programmeHighlights',[])
        assert isinstance(highlights,list) and len(highlights)<=24 and all(isinstance(work,str) and 0<len(work.strip())<=80 for work in highlights),'invalid programme highlights'
        assert len(set(highlights))==len(highlights),'duplicate programme highlight'
        assert len(row['starts'])==len(set(row['starts']))
        assert re.fullmatch(r'[0-9a-f]{64}',row['sourceSha256']) or row['verificationMethod']=='official-page-manual'
        datetime.fromisoformat(row['verifiedAt'])
        for start in row['starts']:
            assert datetime.fromisoformat(start).utcoffset()==timedelta(hours=8)
        revisions = row.get('sessionRevisions', {})
        assert isinstance(revisions, dict) and revisions.keys() <= set(row['starts']), 'revision must reference a current start'
        for revision in revisions.values():
            assert isinstance(revision, dict) and revision.keys() == {'uidStart', 'sequence'}, 'invalid session revision'
            seed = revision['uidStart']
            assert isinstance(seed, str) and re.fullmatch(r'\d{4}-\d{2}-\d{2}T\d{2}:\d{2}\+08:00', seed), 'invalid session UID seed'
            assert datetime.fromisoformat(seed).utcoffset() == TZ.utcoffset(None)
            sequence = revision['sequence']
            assert type(sequence) is int and 1 <= sequence <= 2147483647, 'invalid session sequence'
        seeds = [revisions.get(start, {}).get('uidStart', start)[:16] for start in row['starts']]
        assert len(seeds) == len(set(seeds)), 'duplicate session UID'

def ical_escape(value):
    return value.replace('\\','\\\\').replace('\n','\\n').replace(';','\\;').replace(',','\\,')

def fold_ical(line):
    chunks=[];current=''
    for char in line:
        if len((current+char).encode('utf-8'))>75:
            chunks.append(current);current=' '+char
        else:
            current+=char
    chunks.append(current);return '\r\n'.join(chunks)

def snapshot_time(as_of):
    instant = datetime.fromisoformat(as_of)
    return instant.astimezone(TZ) if instant.tzinfo else instant.replace(tzinfo=TZ)

def needs_review(event, day):
    verified_day = datetime.fromisoformat(event['verifiedAt']).astimezone(TZ).date()
    return event['reviewState'] != 'source-verified' or (day - verified_day).days > 14

def ical(events, as_of, selected=None):
    cutoff = snapshot_time(as_of)
    lines=['BEGIN:VCALENDAR','VERSION:2.0','PRODID:-//Guoyue//Official Performance Calendar//ZH','CALSCALE:GREGORIAN','METHOD:PUBLISH','X-WR-CALNAME:国乐演出日历','X-WR-TIMEZONE:Asia/Shanghai']
    for item in events:
        if needs_review(item, cutoff.date()):
            continue
        for start in item['starts']:
            if datetime.fromisoformat(start) <= cutoff or (selected is not None and (item['id'],start) not in selected):
                continue
            stamp=datetime.fromisoformat(item['verifiedAt']).astimezone(timezone.utc).strftime('%Y%m%dT%H%M%SZ')
            utc=datetime.fromisoformat(start).astimezone(timezone.utc).strftime('%Y%m%dT%H%M%SZ')
            revision = item.get('sessionRevisions', {}).get(start, {})
            uid_start = revision.get('uidStart', start)
            uid=item['id']+'-'+re.sub(r'\D','',uid_start[:16])+'@taitai2025.github.io'
            source_label='售票方公告最后核验' if item.get('sourceChannel')=='ticketing' else '官方信息最后核验'
            if item.get('scheduleCheck'):
                source_label = '排期交叉核对'
            desc=source_label+'：'+item['verifiedAt'][:10]+'。仅记录开场时间，结束时间未填。以主办方最新通知为准。\n'+item['sourceName']+'：'+item['sourceUrl']
            if check := item.get('scheduleCheck'):
                desc+='\\n'+check['name']+'：'+check['url']
            if item.get('programmeHighlights'):
                desc+='\n节目选摘：'+'、'.join(item['programmeHighlights'])
            lines += ['BEGIN:VEVENT', 'UID:'+uid, 'DTSTAMP:'+stamp, 'DTSTART:'+utc]
            if revision:
                lines.append(f'SEQUENCE:{revision["sequence"]}')
            lines += ['SUMMARY:'+ical_escape(item['title']), 'LOCATION:'+ical_escape(item['city']+' · '+item['venue']),
                      'DESCRIPTION:'+ical_escape(desc), 'URL:'+item['sourceUrl'], 'END:VEVENT']
    return '\r\n'.join(fold_ical(x) for x in [*lines,'END:VCALENDAR'])+'\r\n'

def build_programme_archive(api, events, cutoff):
    def announcement_card(event):
        def text(value):
            return escape(str(value), quote=True)

        event_id = text(event['id'])
        dates = ''.join(
            f'<li><time datetime="{text(start)}">{text(start[:10])} · {text(start[11:16])}</time></li>'
            for start in event['starts']
        )
        label = '售票方公告' if event.get('sourceChannel') == 'ticketing' else '演出公告'
        cross = ''
        if check := event.get('scheduleCheck'):
            cross = f'<a href="{text(check["url"])}" target="_blank" rel="noopener noreferrer">{text(check["name"])} ↗</a>'
        state = '<p class="meta">这场的信息还要再核对。可以打开原公告查看。</p>' if event['reviewState'] == 'needs-review' else ''
        if not state and future_starts(event,cutoff) and needs_review(event,cutoff.date()):
            state = '<p class="meta">距离上次核对已超过 14 天。请打开原公告查看演出安排。</p>'
        programme = event.get('programmeHighlights', [])
        years = '|'.join(sorted({start[:4] for start in event['starts']}))
        search = ' '.join(filter(None, [event['title'], event.get('sourceTitle'), event['city'], event['venue'],
                                       event['performer'], event['kind'], event.get('summary'), *programme, *event['starts']]))
        controls = f'data-entry data-city="{text(event["city"])}" data-year="{years}" data-search="{text(search)}"'
        highlights = f'<p>节目选摘 · {text("、".join(programme))}</p>' if programme else ''
        summary = f'<p>{text(event["summary"])}</p>' if event.get('summary') else ''
        return (
            f'<article class="calendar-card calendar-archive-card" id="{event_id}" tabindex="-1" aria-labelledby="{event_id}-title" {controls}>'
            f'<div class="calendar-card-body"><h3 id="{event_id}-title"><a href="#{event_id}">{text(event["title"])}</a></h3>'
            f'<p class="meta">{text(event["city"])} · {text(event["venue"])} · {text(event["kind"])}</p>'
            f'<p>{text(event["performer"])}</p>{summary}'
            f'<ul class="calendar-sessions" aria-label="公告中的开演时间">{dates}</ul>{highlights}{state}'
            f'<p class="meta">{text(event["sourceName"])} · 核验记录 {text(event["verifiedAt"][:10])}</p>'
            f'<p class="actions"><a class="button" href="{text(event["sourceUrl"])}" target="_blank" rel="noopener noreferrer">查看{label} <span aria-hidden="true">↗</span></a>{cross}</p>'
            '</div></article>'
        )

    upcoming, earlier = [], []
    for event in sorted(events, key=lambda row: row['starts'][0], reverse=True):
        entries = upcoming if any(datetime.fromisoformat(start) > cutoff for start in event['starts']) else earlier
        entries.append(announcement_card(event))
    intro = calendar_header(ARCHIVE_ROUTE, '<p>节目资料　按曲名、演出团体或场地查原公告。</p>')
    current = '<section class="shell" data-filter-group><h2>近期公告</h2><div class="calendar-list">' + ''.join(upcoming) + '</div></section>' if upcoming else ''
    older = '<section class="shell" data-filter-group><h2>往期公告</h2><div class="calendar-list">' + ''.join(earlier) + '</div></section>' if earlier else ''
    cities = sorted({event['city'] for event in events})
    years = sorted({start[:4] for event in events for start in event['starts']}, reverse=True)
    city_options = ''.join(f'<option>{escape(city)}</option>' for city in cities)
    year_options = ''.join(f'<option value="{year}">{year} 年</option>' for year in years)
    filters = (f'<form hidden data-filters role="search" id="programme-find" class="calendar-filters" aria-label="筛选节目资料">'
               f'<label>关键词<input type="search" maxlength="180" placeholder="曲目、乐团、节目或场馆"></label>'
               f'<label>城市<select name="city"><option value="">全部城市</option>{city_options}</select></label>'
               f'<label>年份<select name="year"><option value="">全部年份</option>{year_options}</select></label>'
               '<div class="calendar-filter-actions"><button type="reset" class="button">清除筛选</button></div>'
               '</form><p class="filtered-count" role="status" data-filter-status></p>'
               '<p class="callout" hidden data-filter-empty>没有找到匹配的节目。试试其他曲名、城市或年份。</p>')
    note = ('<div class="calendar-page"><div class="shell">' + filters +
            '<p class="meta">以下为发布时的排期和节目选摘。开演时间及调整请以主办方最新公告为准。</p></div>')
    api.output(ARCHIVE_ROUTE, '国乐演出资料与官方公告',
               '查阅全国国乐演出日历收录过的民乐演出、公告时间、演出场馆、节目选摘与原始来源。',
               intro + note + current + older + '</div>', active=ROUTE, script='/scores/filters.js', styles=(calendar_style(),))


def calendar_style():
    # Also used by the standalone calendar refresh workflow.
    digest = sha256((ROOT / 'scores/events/calendar.css').read_bytes()).hexdigest()[:12]
    return f'{ROUTE}calendar.css?v={digest}'


def calendar_header(current, note):
    tabs = [(ROUTE, '全国日历'), ('/scores/campus-events/', '校园演出'), (ARCHIVE_ROUTE, '节目资料')]
    links = ''.join(f'<a href="{url}"' + (' aria-current="page"' if url == current else '') +
                    f'>{label}</a>' for url, label in tabs)
    return (f'<header class="shell playbill-head"><div><h1>民乐演出</h1>{note}</div>'
            f'<nav aria-label="演出栏目">{links}</nav></header>')


def event_card(r, source, day):
    e = lambda v: escape(str(v), quote=True)
    starts = r['starts']
    first = starts[0]
    stale = needs_review(r, day)
    ticketing = r.get('sourceChannel') == 'ticketing'
    check = r.get('scheduleCheck')
    current_label = '排期交叉核对' if check else ('售票方公告已核验' if ticketing else '官方来源已核验')
    label = '待再次核对' if stale else current_label
    source_link = '售票公告' if ticketing else '演出公告'
    highlights = r.get('programmeHighlights', [])
    search = ' '.join(filter(None, [r['title'], r.get('sourceTitle'), r['city'], r['venue'],
                                   source.get('sourceVenue'), r['performer'], r['kind'], r.get('summary'), *highlights]))
    keys = dict(event=r['id'], city=r['city'], kind=r['kind'], verified=r['verifiedAt'][:10], review=r['reviewState'],
                starts=json.dumps(starts), search=search, stale=str(stale).lower())
    keys['source-channel'] = r.get('sourceChannel', 'organizer')
    if check:
        keys['cross-check'] = 'true'
    attrs = ' '.join(f'data-{name}="{e(value)}"' for name, value in keys.items())
    weekday = '一二三四五六日'[date.fromisoformat(first[:10]).weekday()]
    stamp = (f'<div class="calendar-date"><span>{first[:4]}.{first[5:7]}</span><strong>{first[8:10]}</strong>'
             f'<small>周{weekday}</small></div>')
    venue = f'<p class="show-venue">{e(r["venue"])}'
    if r.get('performer') and r['performer'] not in r['title']:
        venue += f'<span>{e(r["performer"])}</span>'
    venue += '</p>'
    detail = f'<p>{e(r["summary"])}</p>' if r.get('summary') else ''
    if highlights:
        detail += f'<p><b>曲目选摘</b>{"、".join(e(x) for x in highlights)}</p>'
    if len(starts) > 1:
        sessions = ''
        for start in starts:
            printed = f'{start[:10]}　{start[11:16]}'
            sessions += (f'<li><time datetime="{e(start)}">{e(printed)}</time>'
                         f'<button class="calendar-session-save" type="button" data-calendar-session="{e(start)}" '
                         f'aria-label="下载这场，{e(printed)}" hidden>下载这场</button></li>')
        detail += f'<ul class="calendar-sessions">{sessions}</ul>'
    detail += f'<p class="source-line">{e(r["sourceName"])}　<span class="calendar-check">{label}</span> · {e(r["verifiedAt"][:10])}'
    if check:
        detail += f'　<a href="{e(check["url"])}" target="_blank" rel="noopener noreferrer">{e(check["name"])} ↗</a>'
    detail += f'</p><a data-programme-link href="{ARCHIVE_ROUTE}#{e(r["id"])}">查看完整资料</a>'
    captions = []
    if len(starts) > 1:
        captions.append(f'<span data-matching-sessions>{len(starts)} 个场次</span>')
    captions.append('曲目与来源' if highlights else '演出资料')
    details = f'<details class="playbill-details"><summary>{" · ".join(captions)}</summary><div>{detail}</div></details>'
    download_label = '下载全部场次' if len(starts)>1 else '下载日历'
    export = (f'<a href="ics/{e(r["id"])}.ics" data-calendar-download download'
              f' aria-label="{download_label}，{e(r["title"])}">{download_label}</a>') if not stale else ''
    export += f'<span data-calendar-review{"" if stale else " hidden"}>请先核对原公告</span>'
    href = f'href="{e(r["sourceUrl"])}" target="_blank" rel="noopener noreferrer"'
    return (
        f'<article id="{e(r["id"])}" class="calendar-card" tabindex="-1" {attrs}>{stamp}'
        '<div class="calendar-card-body">'
        f'<div class="show-meta"><b>{e(r["city"])}</b><time datetime="{e(first)}" data-next-start>{first[11:16]}</time>'
        f'<span>{e(r["kind"])}</span></div>'
        f'<h2><a {href}>{e(r["title"])}</a></h2>{venue}'
        f'<div class="playbill-links"><a {href}>{source_link} <i aria-hidden="true">↗</i></a>{export}{details}</div>'
        '</div></article>'
    )


def build(api, as_of=None):
    data=read_json(AREA/'data.json');sources=read_json(AREA/'sources.json')['sources'];validate(data,sources)
    # Committed snapshots must rebuild byte-for-byte on a different day. Only a
    # successful refresh job changes the snapshot clock; JS uses actual local time.
    snapshot = as_of or data['lastRefreshAttemptAt']
    cutoff = snapshot_time(snapshot)
    as_of = cutoff.date().isoformat()
    visible = []
    for event in data['events']:
        starts = [start for start in event['starts'] if datetime.fromisoformat(start) > cutoff]
        if starts:
            visible.append({**event, 'starts': starts})
    visible.sort(key=lambda row: row['starts'][0])
    cities = sorted(set(row['city'] for row in visible))
    count = sum(len(row['starts']) for row in visible)
    e=lambda x:escape(str(x),quote=True)
    intro = calendar_header(ROUTE, f'<p><span id="show-totals">{len(cities)} 城 · {count} 场</span>　'
                            f'<span><time datetime="{e(snapshot)}">{e(as_of.replace("-", "."))}</time> 更新</span></p>')
    feed_url = api.BASE + ROUTE + 'calendar.ics'
    webcal_url = feed_url.replace('https://', 'webcal://', 1)
    subscribe = (
        '<section class="shell calendar-subscribe" id="subscribe" aria-labelledby="calendar-subscribe-title">'
        '<div><h2 id="calendar-subscribe-title">订阅演出日历</h2>'
        '<p>在日历应用里通过网址订阅，跟进新增场次和时间调整。各应用的刷新时间可能不同。</p></div>'
        '<div><label for="calendar-subscription-address">订阅地址</label><div class="calendar-subscribe-actions">'
        f'<input id="calendar-subscription-address" type="url" value="{e(feed_url)}" readonly spellcheck="false">'
        '<button id="calendar-subscription-copy" class="button" type="button" hidden>复制订阅地址</button>'
        f'<a class="button" data-national-subscribe href="{e(webcal_url)}">在日历中打开</a>'
        '<a class="button" href="calendar.ics" download>下载日历文件</a></div>'
        '<p id="calendar-subscription-feedback" class="meta" role="status"></p></div></section>'
    )
    city_options = ''.join(f'<option>{e(c)}</option>' for c in cities)
    kind_options = ''.join(f'<option>{e(k)}</option>' for k in sorted(set(r['kind'] for r in visible)))
    filters = (
        '<form hidden id="event-filters" class="calendar-filters" role="search" aria-label="筛选演出">'
        '<label>搜索<input name="q" type="search" placeholder="演出、曲目、乐团或场馆" maxlength="120"></label>'
        f'<label>城市<select name="city"><option value="">全部城市</option>{city_options}</select></label>'
        '<label>时间<select name="period"><option value="upcoming">即将上演</option><option value="7">未来 7 天</option>'
        '<option value="30">未来 30 天</option><option value="month">本月</option><option value="next">下月</option>'
        '<option value="custom">自选日期</option></select></label>'
        f'<label>演出形式<select name="kind"><option value="">全部形式</option>{kind_options}</select></label>'
        '<label>公告核对<select name="freshness"><option value="">全部记录</option>'
        '<option value="fresh">14 天内已核验</option><option value="review">待再次核对</option></select></label>'
        '<button type="reset" class="calendar-clear">清除筛选</button>'
        '<div class="calendar-range" hidden><label>起始日期<input name="from" type="date"></label>'
        '<label>结束日期<input name="to" type="date"></label></div></form>'
    )
    source_metadata = {source['id']: source for source in sources}
    cards = ''.join(event_card(row, source_metadata[row['sourceId']], cutoff.date()) for row in visible)
    rail = (
        '<aside class="calendar-rail" aria-label="按日期浏览">'
        '<details class="date-picker" hidden><summary>按月查找演出</summary>'
        '<div class="month-pager"><button type="button" data-month-step="-1" aria-label="上一个月">‹</button>'
        '<h2 id="calendar-month" aria-live="polite"></h2><button type="button" data-month-step="1" aria-label="下一个月">›</button></div>'
        '<div class="month-week" aria-hidden="true"><span>一</span><span>二</span><span>三</span><span>四</span><span>五</span><span>六</span><span>日</span></div>'
        '<div class="month-days" role="group" aria-labelledby="calendar-month"></div>'
        '<div class="month-foot"><span>有演出</span><button type="button" data-all-days>不限日期</button></div></details>'
        '<nav aria-label="演出服务"><a href="#subscribe">订阅日历</a><a href="#submit">推荐演出</a>'
        '<a href="#sources">查看来源</a></nav></aside>'
    )
    body = (intro + f'<section class="shell" id="calendar" aria-label="全国国乐演出日历">{filters}'
            f'<div class="calendar-spread">{rail}<div class="calendar-programmes">'
            '<div class="calendar-count">'
            f'<p id="event-status" role="status" aria-live="polite">共 {len(visible)} 台演出，{count} 场。</p>'
            '<button type="button" id="export-filtered" hidden>下载筛选结果 <span aria-hidden="true">↓</span></button></div>'
            '<button type="button" class="button" id="calendar-export-retry" hidden>重新加载日历</button>'
            '<p class="calendar-export-feedback" id="calendar-export-feedback" role="status" hidden></p>'
            '<noscript><p>以下是更新时公布的场次。启用 JavaScript 后可筛选，并自动隐藏已开演的场次。</p></noscript>'
            f'<div id="event-list" class="calendar-list">{cards}</div>'
            '<p id="event-empty" class="callout" hidden>没有找到符合条件的场次。请更换日期或城市，或清除筛选。</p>'
            '</div></div></section>' + subscribe)
    rows=[]
    attempts={r['id']:r for r in data.get('sources',[])}
    for s in sources:
        run=attempts.get(s['id'],{});state=run.get('state','not-run')
        mode={'discover':'每周查看演出列表','verify':'每周查看这份公告','manual':'由编辑核对公告','recheck':'每周核对这场演出'}[s['mode']]
        status={'ok':'本次已核对场次','manual-only':'见相应演出条目','no-verified-upcoming-record':'这次没找到日期和时间都明确的场次','unavailable':'这次打不开原公告','source-changed':'公告有变动，编辑会再核对','not-run':'待首次检查'}.get(state,state)
        rows.append(f'<li><a href="{e(s["url"])}" target="_blank" rel="noopener noreferrer">{e(s["name"])}</a><span>{mode} · {status}</span></li>')
    body += (
        '<details class="shell playbill-sources" id="sources"><summary>演出来源与更新时间</summary>'
        '<p>这里选录有开演时间和场馆的民乐演出，均按场地当地时间（UTC+8）显示。购票、入场要求和临时变动请查原公告。</p>'
        '<p>部分公告每周检查一次，新场次和改期消息经核对后发布。超过 14 天未核对或信息存疑的场次标为待核对，暂不随日历导出。</p>'
        '<ul class="calendar-sources">' + ''.join(rows) + '</ul></details>'
        '<section class="shell playbill-submit" id="submit"><div><h2>推荐一场演出</h2><p>请附上演出公告、城市、剧场和开场时间。</p></div>'
        '<a class="button" href="/scores/community/share/?type=event#share-draft">推荐演出线索</a></section>'
    )
    # The shared output helper keeps canonical/navigation/sitemap consistent.
    api.output(ROUTE,'全国国乐演出日历','按城市、日期查找有官方来源的民族管弦乐、国乐名家与跨界演出，查看核验日期并下载 iCal。',body,active=ROUTE,script='/scores/events/calendar.js',styles=(calendar_style(),))
    AREA.mkdir(parents=True,exist_ok=True)
    (AREA/'calendar.ics').write_bytes(ical(visible,snapshot).encode('utf-8'))
    (AREA/'ics').mkdir(exist_ok=True)
    expected={f'{r["id"]}.ics' for r in visible}
    # Only remove obsolete generated ICS in the exact calendar directory; never
    # recursively remove directories or touch unrelated authored files.
    for old in (AREA/'ics').glob('event-*.ics'):
        if old.name not in expected:
            old.unlink()
    for r in visible:
        (AREA/'ics'/f'{r["id"]}.ics').write_bytes(ical([r],snapshot).encode('utf-8'))
    # Safe JSON is a public metadata download and supports client-side export.
    write_json(AREA/'calendar.json',{'schemaVersion':1,'asOf':as_of,'lastRefreshAttemptAt':data.get('lastRefreshAttemptAt'),'events':visible})
    build_programme_archive(api, data['events'], cutoff)
    return [ROUTE, ARCHIVE_ROUTE]

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--refresh',action='store_true',help='Opt in to reading configured public official sources')
    parser.add_argument('--build',action='store_true',help='Build the calendar page with the shared site output helper')
    parser.add_argument('--report',type=Path)
    args=parser.parse_args()
    sources=read_json(AREA/'sources.json')['sources'];data=read_json(AREA/'data.json')
    if args.refresh:
        now=datetime.now(TZ).isoformat(timespec='seconds')
        validate(data,sources)
        fetcher=OfficialFetcher();data=update_records(data,sources,fetcher.get,now,post=fetcher.regional_post);validate(data,sources);write_json(AREA/'data.json',data)
        if args.report:
            write_json(args.report,{'attemptedAt':now,'httpRequests':fetcher.requests,'sources':data['sources'],'totalEvents':len(data['events'])})
        print(f'Official refresh: {len(data["events"])} retained productions; {fetcher.requests} bounded HTTP reads. See per-source report.')
    if args.build:
        sys.path.insert(0,str(ROOT/'scripts'))
        spec=importlib.util.spec_from_file_location('score_site',ROOT/'scripts/build-score-site.py')
        api=importlib.util.module_from_spec(spec);spec.loader.exec_module(api)
        build(api)
    if not args.refresh and not args.build:
        validate(data,sources);print(f'Calendar data valid: {len(data["events"])} productions (offline; no verification dates changed).')

if __name__=='__main__':
    main()
