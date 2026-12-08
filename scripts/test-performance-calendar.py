#!/usr/bin/env python3
"""Offline regression checks for actual calendar failure modes; no network."""
import copy
from datetime import datetime, timedelta
import importlib.util
from pathlib import Path
import sys
import tempfile
import unittest
sys.path.insert(0,str(Path(__file__).resolve().parent))
import performance_calendar as pc

class CalendarTests(unittest.TestCase):
    def test_hk_midnight_and_multiple_sessions(self):
        self.assertEqual(pc.parse_dates('2026年12月18日(五) 晚上8:00pm 2026年12月19日(六) 下午5:00pm'),['2026-12-18T20:00+08:00','2026-12-19T17:00+08:00'])
        self.assertEqual(pc.parse_dates('2027/1/1 上午12:00am'),['2027-01-01T00:00+08:00'])
        self.assertEqual(pc.parse_dates('12月11日 19:30'),[])
        self.assertEqual(pc.parse_dates('2026年12月4日、5日，每晚19:00'),['2026-12-04T19:00+08:00','2026-12-05T19:00+08:00'])

    def test_schedule_not_ticket_opening_and_title_not_header(self):
        source={'adapter':'pinned','anchors':['音乐会','剧院'],'title':'音乐会','venue':'南京江苏大剧院','dateSection':r'演出时间[:：]\s*(.*?)\s*演出地点'}
        row=pc.parse_official('<p>音乐会 开票时间：2026年11月13日15:00 演出时间：2026年12月20日14:30 演出地点：剧院</p>',source)
        self.assertEqual(row['starts'],['2026-12-20T14:30+08:00'])
        html='<h1 class="Raleway-light">50樂季</h1><div id="ctitle"><h1 class="Raleway-light">真正演出标题</h1></div><div class="concerts-detail-blk"><div class="cd-field">日期/時間</div><div class="cd-detail">2026年12月5日 晚上7:30pm</div></div><div class="concerts-detail-blk"><div class="cd-field">地點</div><div class="cd-detail">香港文化中心音樂廳</div></div>'
        self.assertEqual(pc.parse_official(html,{'adapter':'hkco'})['title'],'真正演出标题')

    def test_failed_official_read_keeps_good_date_and_facts(self):
        source={'id':'test','url':'https://example.org/official','mode':'verify','adapter':'pinned','maxDetails':1}
        original={'id':'event-test','sourceId':'test','sourceUrl':source['url'],'verifiedAt':'2026-11-20T12:00:00+08:00','title':'Original','city':'北京','starts':['2026-12-20T19:30+08:00']}
        def failed(url): raise OSError('unavailable')
        result=pc.update_records({'events':[original]},[source],failed,'2026-11-30T12:00:00+08:00')
        self.assertEqual(result['events'][0]['verifiedAt'],original['verifiedAt'])
        self.assertEqual(result['events'][0]['title'],'Original')
        self.assertEqual(result['events'][0]['reviewState'],'needs-review')
        self.assertEqual(result['sources'][0]['state'],'unavailable')

    def test_empty_body_is_not_fresh_and_export_does_not_invent_duration(self):
        data=pc.read_json(pc.AREA/'data.json')
        event=copy.deepcopy(next(row for row in data['events'] if row['verificationMethod']=='official-page-parser'))
        event['starts']=['2026-12-11T19:30+08:00']
        source=next(s for s in pc.read_json(pc.AREA/'sources.json')['sources'] if s['id']==event['sourceId'])
        if source['mode']=='discover':
            source={**source,'mode':'verify','url':event['sourceUrl']}
        def empty(url):return '<html><title>error</title><body>OK</body></html>','0'*64
        result=pc.update_records({'events':[event]},[source],empty,'2026-12-01T12:00:00+08:00')
        self.assertEqual(result['events'][0]['verifiedAt'],event['verifiedAt'])
        self.assertEqual(result['events'][0]['reviewState'],'needs-review')
        event['reviewState']='source-verified'
        text=pc.ical([event],'2026-11-30')
        self.assertIn('DTSTART:20261211T113000Z',text)
        self.assertNotIn('DTEND:',text)
        self.assertTrue(all(len(line.encode())<=75 for line in text.split('\r\n')))
        self.assertNotIn('BEGIN:VEVENT',pc.ical([event],'2026-12-12'))

    def test_reordered_official_query_preserves_one_event_and_its_existing_id(self):
        listing_link='https://example.org/event?mode=concert&id=2026'
        original_link='https://example.org/event?id=2026&mode=concert'
        now='2026-11-30T12:00:00+08:00'
        source={'id':'test','name':'剧院','url':listing_link,'mode':'verify','adapter':'pinned',
                'anchors':['音乐会','剧院'],'title':'音乐会','venue':'南京江苏大剧院',
                'dateSection':r'演出时间[:：]\s*(.*?)\s*演出地点'}
        original={'id':'event-original','sourceId':'test','sourceUrl':original_link,'title':'音乐会',
                  'verifiedAt':now,'starts':['2026-12-20T14:30+08:00']}
        def fetch(url):
            return '<p>音乐会 演出时间：2026年12月20日14:30 演出地点：剧院</p>','0'*64
        updated=pc.update_records({'events':[original]},[source],fetch,now)
        self.assertEqual(len(updated['events']),1)
        self.assertEqual(updated['events'][0]['id'],'event-original')
        self.assertEqual(updated['events'][0]['sourceUrl'],original_link)
        self.assertEqual(updated['sources'][0]['eventsVerified'],1)

    def test_distinct_poster_programs_survive_weekly_refresh(self):
        url='https://example.org/festival'
        now='2026-11-30T12:00:00+08:00'
        source={'id':'festival','name':'Festival','url':url,'mode':'manual','entries':['first','second']}
        def program(entry):
            return {'id':pc.record_id(url,entry),'sourceId':'festival','sourceUrl':url,'sourceEntry':entry,
                    'sourceSha256':'0'*64,'verificationMethod':'official-poster-manual','title':entry,
                    'city':'乌鲁木齐','venue':'乌鲁木齐音乐厅','starts':['2026-12-11T21:00+08:00'],
                    'reviewState':'source-verified','verifiedAt':now}
        def unexpected_fetch(url):
            self.fail('Manual poster sources should not be fetched by the weekly verifier')
        rows=[program('first'),program('second')]
        refreshed=pc.update_records({'events':rows},[source],unexpected_fetch,'2026-12-01T12:00:00+08:00')
        self.assertEqual({row['id'] for row in refreshed['events']},{row['id'] for row in rows})
        self.assertEqual(refreshed['sources'][0]['checkedAt'],now)
        self.assertEqual(refreshed['sources'][0]['eventsVerified'],2)
        pc.validate(refreshed,[source])
        with self.assertRaisesRegex(AssertionError,'unknown program'):
            pc.validate({'events':[program('unknown')]},[source])

    def test_official_announcement_has_distinct_concerts_and_searchable_works(self):
        data=pc.read_json(pc.AREA/'data.json')
        beijing=[row for row in data['events'] if row['sourceId']=='ncpa-beijing-orchestra-dec-2026']
        self.assertEqual({row['starts'][0] for row in beijing},{'2026-12-09T19:30+08:00','2026-12-18T19:30+08:00'})
        self.assertEqual(len({row['id'] for row in beijing}),2)
        suzhou=next(row for row in data['events'] if row['sourceId']=='szculture-huayuesuyun-2027')
        self.assertEqual(suzhou['starts'],['2027-01-01T19:30+08:00'])
        folded=pc.ical([suzhou],'2026-11-30').replace('\r\n ','')
        self.assertIn('DTSTART:20270101T113000Z',folded)
        self.assertIn('节目选摘：我的祖国、江苏民歌联奏、牡丹亭·游园、丝绸之路、龙舞',folded)

    def test_snapshot_ical_uses_start_time_and_fourteen_day_cutoff(self):
        event = copy.deepcopy(pc.read_json(pc.AREA/'data.json')['events'][0])
        event.update(verifiedAt='2026-11-30T10:00+08:00', sourceChannel='ticketing',
                     starts=['2026-12-03T19:30+08:00','2026-12-03T21:30+08:00'])
        text = pc.ical([event], '2026-12-03T19:30+08:00')
        self.assertNotIn('DTSTART:20261203T113000Z', text)
        self.assertIn('DTSTART:20261203T133000Z', text)
        self.assertIn('DESCRIPTION:售票方公告最后核验', text)
        event['starts'] = ['2026-12-20T14:30+08:00']
        self.assertIn('BEGIN:VEVENT', pc.ical([event], '2026-12-14T15:59:59Z'))
        self.assertNotIn('BEGIN:VEVENT', pc.ical([event], '2026-12-14T16:00:00Z'))
        event['reviewState'] = 'needs-review'
        self.assertNotIn('BEGIN:VEVENT', pc.ical([event], '2026-12-01T08:00+08:00'))

    def test_committed_data_and_deterministic_snapshot(self):
        data=pc.read_json(pc.AREA/'data.json');pc.validate(data,pc.read_json(pc.AREA/'sources.json')['sources'])
        self.assertGreater(len(data['events']),2)
        class Api:
            @staticmethod
            def hero(*args):return ''
            @staticmethod
            def output(*args,**kwargs):Api.page=(args,kwargs)
        with tempfile.TemporaryDirectory() as tmp:
            original=pc.AREA;pc.AREA=Path(tmp)
            try:
                for filename in ('data.json','sources.json'):
                    (pc.AREA/filename).write_bytes((original/filename).read_bytes())
                pc.build(Api);first=Api.page
                files={p.relative_to(pc.AREA).as_posix():p.read_bytes() for p in pc.AREA.rglob('*') if p.is_file()}
                class WrongClock:
                    @staticmethod
                    def now(*args):raise AssertionError('Normal build must not consult the wall clock')
                    fromisoformat=staticmethod(pc.datetime.fromisoformat)
                clock=pc.datetime;pc.datetime=WrongClock
                try:
                    # The generated clock remains the committed snapshot, even
                    # when the wall-clock provider is unavailable/different.
                    pc.build(Api)
                finally:pc.datetime=clock
                self.assertEqual(first,Api.page)
                self.assertEqual(files,{p.relative_to(pc.AREA).as_posix():p.read_bytes() for p in pc.AREA.rglob('*') if p.is_file()})
                self.assertEqual(pc.read_json(pc.AREA/'calendar.json')['asOf'],data['lastRefreshAttemptAt'][:10])
            finally:pc.AREA=original

    def test_refresh_counts_future_sessions_by_instant_and_preserves_actual_archive(self):
        day = '2026-12-08'
        url = 'https://example.org/concert'
        source = {'id':'test', 'name':'剧院', 'url':url, 'mode':'verify', 'adapter':'pinned',
                  'anchors':['音乐会','江苏大剧院'], 'title':'音乐会', 'venue':'江苏大剧院',
                  'dateSection':r'演出时间：(.+?) 演出地点'}
        def fetch(schedule):
            return lambda url: (
                f'<p>音乐会 演出时间：{schedule} 演出地点：江苏大剧院</p>', '0'*64,
            )

        for now in (day + 'T16:00:00+08:00', day + 'T08:00:00Z'):
            with self.subTest(now=now):
                expired = fetch('2026年12月8日 14:30；2026年12月8日 16:00')
                before = pc.update_records({}, [source], expired, day+'T12:00:00+08:00')
                fresh = pc.update_records({}, [source], expired, now)
                archived = pc.update_records(before, [source], expired, now)
                self.assertEqual(fresh['events'], [])
                self.assertEqual(archived['events'], before['events'])
                self.assertEqual(archived['sources'][0]['eventsVerified'], 0)
                self.assertEqual(archived['sources'][0]['pastArchived'], 1)
                self.assertEqual(archived['sources'][0]['state'], 'no-verified-upcoming-record')
                evening = fetch('2026年12月8日 16:00；2026年12月8日 20:00')
                updated = pc.update_records(before, [source], evening, now)
                self.assertEqual(updated['sources'][0]['eventsVerified'], 1)
                ical = pc.ical(updated['events'], now)
                self.assertNotIn('DTSTART:20261208T080000Z', ical)
                self.assertIn('DTSTART:20261208T120000Z', ical)
                rejected = pc.update_records(updated, [source], expired, now)
                self.assertEqual(rejected['events'][0]['starts'], updated['events'][0]['starts'])
                self.assertEqual(rejected['events'][0]['reviewState'], 'needs-review')

    def test_weekly_listing_error_does_not_relabel_historical_events(self):
        source = {'id':'test', 'url':'https://example.org/listing', 'mode':'discover'}
        def programme(name, start):
            return {'id':name, 'sourceId':'test', 'sourceUrl':'https://example.org/'+name,
                    'city':'杭州', 'starts':[start], 'reviewState':'source-verified',
                    'lastAttemptAt':'2026-12-01T11:30:00+08:00'}
        before = [programme('previous','2026-12-01T19:00+08:00'),
                  programme('future','2026-12-25T19:00+08:00')]
        def failed(url):
            raise OSError('unavailable')
        result = pc.update_records({'events':before}, [source], failed, '2026-12-08T12:00+08:00')
        self.assertEqual(result['events'][0], before[0])
        self.assertEqual(result['events'][1]['reviewState'], 'needs-review')
        self.assertEqual(result['sources'][0]['pastArchived'], 1)

    def test_manual_count_checks_future_time_and_same_deadline_as_calendar(self):
        source = {'id':'test', 'url':'https://example.org/notice', 'mode':'manual'}
        template = {'sourceId':'test', 'sourceUrl':source['url'], 'reviewState':'source-verified',
                    'city':'杭州'}
        records = [
            {**template, 'id':'past', 'sourceEntry':'past',
             'starts':['2026-12-08T12:00+08:00'], 'verifiedAt':'2026-12-01T13:00+08:00'},
            {**template, 'id':'stale', 'sourceEntry':'stale',
             'starts':['2026-12-09T14:00+08:00'], 'verifiedAt':'2026-11-23T23:59+08:00'},
            {**template, 'id':'fresh', 'sourceEntry':'fresh',
             'starts':['2026-12-09T15:00+08:00'], 'verifiedAt':'2026-11-24T01:00+08:00'},
        ]
        result = pc.update_records({'events':records}, [source], None, '2026-12-08T12:00:00+08:00')
        self.assertEqual(result['sources'][0]['eventsVerified'], 1)
        self.assertEqual(result['sources'][0]['pastArchived'], 1)
        self.assertEqual(result['events'], records)

    def test_hkco_current_notice_is_checked_without_scanning_unrelated_copy(self):
        html = '<h1>2020年的另一場演出已取消</h1><div id="ctitle"><h1>絲竹之聲</h1></div>'
        def field(label, text):
            return (f'<div class="concerts-detail-blk"><div class="cd-field">{label}</div>'
                    f'<div class="cd-detail">{text}</div></div>')
        date = '2026年12月18日晚上7:30pm'
        html += field('地點', '香港文化中心音樂廳')
        parsed = pc.parse_official(html + field('日期/時間', date) +
                                   field('備註', '門票不得退款或改期。'), {'adapter':'hkco'})
        self.assertEqual(parsed['starts'], ['2026-12-18T19:30+08:00'])
        for schedule, notes in ((date, '本場音樂會因故取消，退款安排另行通知。'),
                                (date + '（取消）', '')):
            with self.subTest(schedule=schedule, notes=notes):
                with self.assertRaisesRegex(ValueError, 'requires schedule review'):
                    pc.parse_official(html + field('日期/時間', schedule) + field('備註', notes),
                                      {'adapter':'hkco'})

    def test_fixed_kaohsiung_programme_detects_changes_beyond_start_and_venue(self):
        cfg = {
            'adapter':'kpcaf', 'title':'《好年》新年音乐会', 'sourceTitle':'《好年》新年音樂會',
            'venue':'大东文化艺术中心', 'sourceVenue':'大東文化藝術中心',
        }
        html = ('<main class="page-content"><h1 class="pagetitle">《好年》新年音樂會</h1>'
                '<div class="post-meta"><span class="post-date">時間 : 2027/1/17 (日) 14:30</span>'
                '<span class="post-category"><a href="#">地點 : 大東文化藝術中心</a></span></div>'
                '<article class="blog-post standard-post"><div class="content pb--50 mb--35">'
                '<p>【演出人員異動公告】擊樂獨奏：楊千儀。</p></div></article></main>')
        root = pc.Document(html).root
        cfg['approvedProgrammeSha256'] = pc.programme_digest(pc.kaohsiung_programme(root)[3])
        record = pc.parse_official(html, cfg)
        self.assertEqual(record['starts'], ['2027-01-17T14:30+08:00'])
        self.assertEqual(record['city'], '高雄')
        with self.assertRaisesRegex(ValueError, 'performer wording changed'):
            pc.parse_official(html.replace('楊千儀', '另一位演出者'), cfg)
        self.assertIsNone(pc.parse_official(html.replace('大東文化藝術中心','另一座劇院'), cfg))

    def test_lcsd_confirms_the_title_url_year_and_exact_weekday(self):
        url = 'https://www.lcsd.gov.hk/sc/mo/activities/traineesevents/musicnconcert/2027YCO.html'
        title = '2027香港青年中乐团周年音乐会'
        cfg = {'adapter':'lcsd-music-office', 'url':url, 'sourceTitle':title, 'title':title,
               'sourceVenue':'沙田大会堂演奏厅', 'venue':'沙田大会堂演奏厅'}
        html = ('<main class="school_prog_inside" id="main">'
                f'<h2 class="title">{title}</h2><table><tr><td><strong>1月30日（星期六）晚上7时30分'
                '<br>沙田大会堂演奏厅</strong></td></tr></table>'
                '<div class="training-nav-form content-tab"><div class="detail">门票12月30日发售</div>'
                '<div class="detail">丰年祭。节目及表演者如有更改，恕不另行通知。</div>'
                '<div class="detail">乐曲简介。</div><div class="detail">指挥。</div></div></main>')
        cfg['approvedProgrammeSha256'] = pc.programme_digest(pc.lcsd_programme(pc.Document(html).root)[3])
        row = pc.parse_official(html, cfg)
        self.assertEqual(row['starts'], ['2027-01-30T19:30+08:00'])
        self.assertEqual(row['city'], '香港')
        self.assertEqual(pc.parse_official(html.replace('12月30日发售','即将发售'), cfg), row)
        self.assertIsNone(pc.parse_official(html.replace('星期六', '星期日'), cfg))
        self.assertIsNone(pc.parse_official(html, {**cfg,'url':url.replace('2027','2026')}))
        with self.assertRaisesRegex(ValueError, 'requires schedule review'):
            pc.parse_official(html.replace('<strong>', '<strong>本场音乐会因故取消。'), cfg)

    def test_zzu_schedule_only_verifies_the_selected_concert_section(self):
        config = next(source for source in pc.read_json(pc.AREA/'sources.json')['sources']
                      if source['id'] == 'zzuniv-henan-fenghua-guoyun-2026')
        html = ('<article>郑州大学关于开展2027年迎新年系列文化活动的通知 '
                '信息来源：郑州大学精神文明建设指导委员会 '
                '（一）其他迎新活动 时间：2030年12月20日19:30 '
                '（二）“高雅艺术进校园”——“风华国韵”河南民族乐团专场音乐会 '
                '时间：2026年12月22日19:00 地点：主校区中心体育馆 承办单位：党委宣传部 '
                '协办单位：艺术教育中心 （三）另一活动 时间：2026年12月25日15:30 </article>')
        row = pc.parse_official(html, config)
        self.assertEqual(row['city'], '郑州')
        self.assertEqual(row['starts'], ['2026-12-22T19:00+08:00'])
        for invalid in (html.replace('主校区中心体育馆', '其他校区场馆'),
                        html.replace('2026年12月22日19:00', '时间待定'),
                        html.replace('协办单位：艺术教育中心', '协办单位：艺术教育中心。本场演出取消。')):
            self.assertIsNone(pc.parse_official(invalid, config))

if __name__=='__main__':unittest.main()
