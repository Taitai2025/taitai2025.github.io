#!/usr/bin/env python3
"""Offline regression checks for actual calendar failure modes; no network."""
import copy
from datetime import datetime, timedelta
import importlib.util
import json
from pathlib import Path
import sys
import tempfile
import unittest
sys.path.insert(0,str(Path(__file__).resolve().parent))
import performance_calendar as pc

class CalendarTests(unittest.TestCase):
    def test_reviewed_tco_programme_carries_both_sessions_and_excludes_the_talk(self):
        html = ('<div class="page-content"><h2 class="title">春樂</h2>'
                '<div class="essay">2027/04/24（六）14:30 2027/04/25（日）14:30 '
                '臺北市中山堂光復廳 票價 400 演前導聆 2027/04/25（日）13:30 笛子演奏</div></div>')
        section = pc.Document(html).root.find(lambda n:n.has('essay'))
        source = {'adapter':'tco-programme', 'title':'春樂', 'sourceTitle':'春樂',
                  'approvedProgrammeSha256':pc.programme_digest([section]),
                  'venue':'臺北市中山堂光復廳', 'performer':'試演團'}
        record = pc.parse_official(html, source)
        self.assertEqual(record['starts'], ['2027-04-24T14:30+08:00','2027-04-25T14:30+08:00'])
        self.assertIsNone(pc.parse_official(html.replace('14:30','15:30'),source))
        self.assertIsNone(pc.parse_official(html.replace('笛子演奏','二胡演奏'),source))
        self.assertIsNone(pc.parse_official(html.replace('春樂','春樂（取消）'),source))
        self.assertIsNone(pc.parse_official(html.replace('class="essay"','class="other"'),source))

    def test_listing_defers_to_a_separately_verified_concert_notice(self):
        stamp='2026-12-26T15:45:00+08:00'
        detail='https://example.org/concert/5'
        listing={'id':'feed','mode':'discover','url':'https://example.org/shows',
                 'name':'演出列表','adapter':'cnto','detailPattern':r'/concert/\d+$','maxDetails':2}
        manual={'id':'editor','mode':'manual','url':detail,'name':'节目公告'}
        record={'id':'concert','city':'北京','sourceId':'editor','sourceUrl':detail,'verifiedAt':stamp,
                'starts':['2027-01-05T19:30+08:00'],'reviewState':'source-verified'}
        calls=[]
        def fetch(url):
            calls.append(url)
            return '<a href="/concert/5">联演</a>','a'*64
        for order in ([listing,manual],[manual,listing]):
            calls.clear()
            result=pc.update_records({'events':[record]},order,fetch,stamp)
            self.assertEqual(calls,[listing['url']])
            self.assertEqual(result['events'],[record])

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

    def test_hash_routed_theatre_notices_have_separate_identity(self):
        landing = 'https://example.org/'
        first_notice = landing + '#/detail?productId=9984200&lang=zh'
        duplicate = landing + '#/detail?lang=zh&productId=9984200'
        second_notice = landing + '#/detail?lang=zh&productId=9984201'
        self.assertEqual(pc.source_key(first_notice), pc.source_key(duplicate))
        self.assertNotEqual(pc.source_key(first_notice), pc.source_key(second_notice))
        self.assertEqual(pc.source_key(landing+'#programme'),pc.source_key(landing+'#seats'))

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

    def test_known_taipei_and_taoyuan_read_only_approved_performance(self):
        taipei = {'adapter': 'taipei-known', 'url': pc.TAIPEI_PERFORMANCE}
        taipei_html = '''
            <div class="programDetailGroup">
              <div class="programCardRow_1">
                <div class="programTitleList"><div>場次:</div><div>國樂甲
                  <span class="t_r">2027/01/16 14:30 ~ 2027/01/16 16:05</span>
                </div></div>
              </div>
              <div class="programicon_05">場 地 臺灣戲曲中心大表演廳</div>
              <div id="collapseOne"><div class="html">演出曲目：曲目甲</div></div>
            </div>'''
        taipei_info = pc.regional_observation(taipei_html, taipei)
        self.assertEqual(taipei_info['starts'], ['2027-01-16T14:30+08:00'])
        self.assertEqual(taipei_info['venue'], '臺灣戲曲中心大表演廳')
        extra = '<span class="t_r">2027/01/16 19:30 ~ 2027/01/16 21:00</span>'
        extra_slot = taipei_html.replace('</span>', '</span>' + extra, 1)
        prior = {**taipei_info, 'id': 'taipei-fixture', 'verifiedAt': '2026-12-08T08:00+08:00'}
        approved = {**taipei, 'approvedProgrammeSha256': taipei_info['programmeSha256']}
        report = {'errors': []}
        attempt = '2026-12-09T09:20+08:00'
        retained = pc.recheck_regional(approved, prior, report, lambda _: (extra_slot, 'f'*64), None,
                                     attempt, pc.snapshot_time(attempt))
        self.assertEqual(report['state'], 'unavailable')
        self.assertEqual(retained['verifiedAt'], prior['verifiedAt'])
        self.assertEqual(retained['starts'], prior['starts'])
        self.assertEqual(retained['reviewState'], 'needs-review')
        with self.assertRaisesRegex(ValueError, 'outside'):
            pc.regional_observation(taipei_html, {**taipei, 'url': taipei['url'].replace('65113', '65114')})
        with self.assertRaisesRegex(ValueError, 'cancellation'):
            pc.regional_observation(taipei_html.replace('演出曲目：曲目甲','演出延期'), taipei)

        taoyuan = {'adapter': 'taoyuan-known', 'url': min(pc.TAOYUAN_PERFORMANCES)}
        taoyuan_html = '''
            <section class="sectionAll section1500"><h2>新春音樂會</h2>
              <div class="stickyInfo">
                <div class="date"><h3>2027.02.20 六</h3><h3>19:30</h3></div>
                <div class="place"><p>場地</p><h3>中壢藝術館音樂廳</h3></div>
              </div>
              <div class="editor"><h2>節目介紹</h2><p>曲目乙</p></div>
            </section>
            <section class="sectionAll section1500"><div class="date">2027.03.28 14:30</div></section>'''
        taoyuan_info = pc.regional_observation(taoyuan_html, taoyuan)
        self.assertEqual(taoyuan_info['starts'], ['2027-02-20T19:30+08:00'])
        self.assertEqual(taoyuan_info['venue'], '中壢藝術館音樂廳')
        prior = {**taoyuan_info, 'id': 'fixture-event', 'verifiedAt': '2026-12-08T08:00+08:00'}
        approved = {**taoyuan, 'approvedProgrammeSha256': taoyuan_info['programmeSha256']}
        attempt = '2026-12-09T09:20+08:00'
        cutoff = pc.snapshot_time(attempt)
        def changed(_url):
            return taoyuan_html.replace('19:30', '19:45'), 'f'*64
        report = {}
        retained = pc.recheck_regional(approved, prior, report, changed, None, attempt, cutoff)
        self.assertEqual(report['state'], 'source-changed')
        self.assertEqual(report['proposal']['changedFields'], ['starts'])
        self.assertEqual(retained['starts'], prior['starts'])
        self.assertEqual(retained['verifiedAt'], prior['verifiedAt'])
        self.assertEqual(retained['reviewState'], 'needs-review')

    def test_same_day_official_reschedule_keeps_original_uid_across_refreshes(self):
        url = 'https://example.org/reschedule'
        source = {'id': 'verify', 'name': '剧院', 'url': url, 'mode': 'verify', 'adapter': 'pinned',
                  'title': '音乐会', 'venue': '南京江苏大剧院', 'anchors': ['音乐会', '江苏大剧院'],
                  'dateSection': r'演出时间[:：]\s*(.*?)\s*演出地点'}
        initial = {'events': []}
        changes = [(20, '19:30'), (20, '20:00'), (20, '20:00'), (20, '19:30')]
        stamps = ['20261220T113000Z', '20261220T120000Z', '20261220T120000Z', '20261220T113000Z']
        expected_sequences = [0, 1, 1, 2]
        for (day, clock), stamp, sequence in zip(changes, stamps, expected_sequences):
            def fetch(_url):
                return f'<p>音乐会 演出时间：2026年12月{day}日{clock} 演出地点：江苏大剧院</p>', 'a'*64
            now = '2026-12-08T11:00:00+08:00'
            initial = pc.update_records(initial, [source], fetch, now)
            pc.validate(initial, [source])
            event, = initial['events']
            output = pc.ical([event], now).replace('\r\n ', '')
            self.assertIn(f'UID:{event["id"]}-202612201930@taitai2025.github.io', output)
            self.assertIn('DTSTART:' + stamp, output)
            self.assertEqual(f'SEQUENCE:{sequence}' in output, sequence > 0)
            if not sequence:
                self.assertNotIn('SEQUENCE:', output)
        original, = initial['events']
        for day, clock, checked_at in ((21, '19:30', '2026-12-08T11:00:00+08:00'),
                                       (20, '20:00', '2026-12-20T19:45:00+08:00')):
            proposed = pc.update_records(initial, [source], fetch, checked_at)
            source_result, = proposed['sources']
            review, = source_result['scheduleReview']
            self.assertEqual(source_result['state'], 'source-changed')
            self.assertEqual(review['observedStarts'], [f'2026-12-{day}T{clock}+08:00'])
            self.assertEqual(proposed['events'][0]['starts'], original['starts'])
            self.assertEqual(proposed['events'][0]['verifiedAt'], original['verifiedAt'])
            self.assertEqual(proposed['events'][0]['sessionRevisions'], original['sessionRevisions'])
        day, clock = 20, '19:30'
        multiple = {'events': [{**original, 'starts': ['2026-12-18T19:30+08:00', *original['starts']],
                                'programmeHighlights': ['已核对曲目']}]}
        after_first = pc.update_records(multiple, [source], fetch, '2026-12-19T11:00:00+08:00')
        self.assertEqual(after_first['sources'][0]['state'], 'ok')
        self.assertEqual(after_first['events'][0]['starts'], multiple['events'][0]['starts'])
        self.assertEqual(after_first['events'][0]['programmeHighlights'], ['已核对曲目'])
        before_first = pc.update_records(multiple, [source], fetch, '2026-12-17T11:00:00+08:00')
        self.assertEqual(before_first['sources'][0]['state'], 'source-changed')
        self.assertEqual(before_first['events'][0]['starts'], multiple['events'][0]['starts'])
        approved = {**original, 'starts': ['2026-12-21T19:30+08:00'],
                    'sessionRevisions': {'2026-12-21T19:30+08:00': {'uidStart': '2026-12-20T19:30+08:00', 'sequence': 3}}}
        moved = pc.ical([approved], '2026-12-08')
        self.assertIn(f'UID:{approved["id"]}-202612201930@taitai2025.github.io', moved)
        self.assertIn('SEQUENCE:3', moved)
        self.assertIn('DTSTART:20261221T113000Z', moved)
        changed = {'events': [copy.deepcopy(approved)]}
        event, = changed['events']
        event['starts'].append('2026-12-21T20:00+08:00')
        event['sessionRevisions'][event['starts'][1]] = {'uidStart': '2026-12-20T19:30+08:00', 'sequence': 1}
        with self.assertRaisesRegex(AssertionError, 'duplicate session UID'):
            pc.validate(changed, [source])

    def test_committed_data_and_deterministic_snapshot(self):
        data=pc.read_json(pc.AREA/'data.json');pc.validate(data,pc.read_json(pc.AREA/'sources.json')['sources'])
        self.assertGreater(len(data['events']),2)
        class Api:
            BASE = "https://taitai2025.github.io"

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

    def test_hkco_additional_show_has_its_own_time_and_calendar_entry(self):
        for day, hour, suffix in [(9, 15, ''), (23, 14, 'pm')]:
            with self.subTest(day=day):
                data = f'2027年5月{day-1}日(六) 晚上8:00{suffix} 2027年5月{day}日(日) 下午{hour - 12}:00{suffix}、晚上8:00{suffix}'
                self.assertEqual(pc.hkco_starts(data), [
                    f'2027-05-{day-1:02}T20:00+08:00', f'2027-05-{day:02}T{hour}:00+08:00',
                    f'2027-05-{day:02}T20:00+08:00'])
        for extra in ('–晚上8:00', '、8:00', '（晚上8:00散場）'):
            self.assertEqual(pc.hkco_starts('2027年5月9日(日) 下午3：00' + extra), ['2027-05-09T15:00+08:00'])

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

class RegionalRecheckTests(unittest.TestCase):
    now = '2026-12-15T12:00:00+08:00'
    earlier = '2026-12-08T19:00:00+08:00'

    def xinghai(self, entry):
        source = {'id':'xinghai-'+entry,'url':pc.XINGHAI_PAGE+entry,'mode':'recheck',
                  'name':'官方场馆','adapter':'xinghai-known','entries':[entry],'programId':entry,
                  'entryEvidence':'official-page-manual'}
        raw = {'success':True,'errcode':'0000','data':{'id':int(entry),'fullCnName':'阮咸独奏音乐会',
               'stadiumName':'星海音乐厅','venueName':'室内乐演奏厅','startTime':'2026-12-20 20:00:00',
               'endTime':'2026-12-20 21:59:59','status':'Y','releaseFlag':'Y','closed':'N',
               'showContent':'<article><p>演奏者甲</p><ul><li>测试曲目</li></ul></article>'}}
        observed = pc.regional_observation(json.dumps(raw),source)
        source['approvedProgrammeSha256'] = observed.pop('programmeSha256')
        row = {**observed,'sourceId':source['id'],'sourceUrl':source['url'],'sourceEntry':entry,
               'sourceSha256':'4'*64,'verificationMethod':'official-page-manual','sourceName':'官方场馆',
               'summary':'保留人工说明。','programmeHighlights':['测试曲目'],'performer':'演奏者甲','sourceChannel':'ticketing',
               'kind':'民族器乐专场','city':'广州','reviewState':'source-verified','verifiedAt':self.earlier,
               'id':pc.record_id(source['url'],entry)}
        return source,row,raw

    def test_post_results_are_scoped_to_one_known_id_and_preserve_approved_labels(self):
        left,left_row,first = self.xinghai('22047')
        right,right_row,second = self.xinghai('22048')
        self.assertNotEqual(pc.event_source_key(left_row), pc.event_source_key(right_row))
        calls = []
        def post(source):
            calls.append(source['programId'])
            return json.dumps(first if source is left else second),'6'*64
        def fetch(_): self.fail('Xinghai schedule details use the bounded POST source')
        updated = pc.update_records({'events':[left_row,right_row]},[left,right],fetch,self.now,post=post)
        self.assertEqual(calls,['22047','22048'])
        self.assertEqual(len(updated['events']),2)
        pc.validate(updated,[left,right])
        for row in updated['events']:
            self.assertEqual(row['verifiedAt'],self.now)
            self.assertEqual(row['sourceChannel'],'ticketing')
            self.assertEqual(row['programmeHighlights'],['测试曲目'])
        self.assertIn('售票方公告最后核验',pc.ical(updated['events'],self.now))

    def test_moved_time_and_changed_programme_remain_unpublished_observations(self):
        source,prior,raw = self.xinghai('22047')
        raw['data']['startTime'] = '2026-12-20 20:30:00'
        raw['data']['showContent'] = '<p>演奏者乙 · 新节目</p>'
        result = pc.update_records({'events':[prior]},[source],None,self.now,post=lambda cfg:(json.dumps(raw),'7'*64))
        item, = result['events']
        self.assertEqual(item['verifiedAt'],self.earlier)
        self.assertEqual(item['lastAttemptAt'],self.now)
        self.assertEqual(item['starts'], ['2026-12-20T20:00+08:00'])
        self.assertEqual(item['sourceSha256'],'4'*64)
        self.assertEqual(item['reviewState'],'needs-review')
        self.assertNotIn('BEGIN:VEVENT',pc.ical([item],self.now))
        report, = result['sources']
        self.assertEqual(report['state'],'source-changed')
        self.assertEqual(report['proposal']['changedFields'],['starts','programmeSha256'])
        self.assertEqual(report['proposal']['observed']['starts'],['2026-12-20T20:30+08:00'])
        self.assertEqual(report['proposal']['approved']['starts'],prior['starts'])
        self.assertNotIn('新节目',json.dumps(report,ensure_ascii=False))

    def test_identity_mismatches_closure_and_failed_network_do_not_renew(self):
        source,prior,raw = self.xinghai('22047')
        def unavailable(_): raise OSError('offline')
        for post in (unavailable, lambda _:('not JSON','5'*64),
                     lambda _:(json.dumps({**raw,'data':{**raw['data'],'id':22048}}),'5'*64),
                     lambda _:(json.dumps({**raw,'data':{**raw['data'],'closed':'Y'}}),'5'*64)):
            with self.subTest(post=post):
                result = pc.update_records({'events':[prior]},[source],None,self.now,post=post)
                row, = result['events']
                self.assertEqual(row['verifiedAt'],self.earlier)
                self.assertEqual(row['starts'],prior['starts'])
                self.assertEqual(row['reviewState'],'needs-review')
                self.assertEqual(result['sources'][0]['state'],'unavailable')
                self.assertEqual(result['sources'][0]['eventsVerified'],0)
        with self.assertRaisesRegex(ValueError,'outside'):
            pc.approved_regional_identity({**source,'url':pc.XINGHAI_PAGE+'22048'})
        later = pc.update_records({'events':[prior]},[source],None,'2026-12-24',post=lambda _:self.fail('Do not poll completed dates'))
        self.assertEqual(later['events'],[prior])

    def test_shenzhen_uses_only_performance_time_and_detects_changed_programme(self):
        source = {'id':'shenzhen','url':pc.SHENZHEN_PAGE+'100000500759196.html','mode':'recheck',
                  'adapter':'shenzhen-known'}
        html = ('<title>琵琶室内乐音乐会</title><div class="performanceShow"><div class="msgList"><ul>'
                '<li>演出：师生组合</li><li>地点：深圳音乐厅二楼金树大厅</li>'
                '<li>时间：2026年12月19日 (星期六) 15:00</li></ul></div></div>'
                '<div class="tabContent2 content"><p>2026年12月17日 12:00 开票，2026年12月19日14:20检票</p>'
                '<p>节目：第一首曲目</p></div>')
        result = pc.regional_observation(html,source)
        self.assertEqual(result['starts'],['2026-12-19T15:00+08:00'])
        changed = pc.regional_observation(html.replace('第一首曲目','另一首曲目'),source)
        self.assertNotEqual(changed['programmeSha256'],result['programmeSha256'])
        with self.assertRaisesRegex(ValueError,'one clear start'):
            pc.regional_observation(html.replace('2026年12月19日 (星期六) 15:00','时间待定'),source)

    def test_post_transport_keys_by_id_and_blocks_redirects(self):
        from unittest.mock import patch
        from urllib.request import Request

        fetcher = pc.OfficialFetcher()
        left,_,_ = self.xinghai('22047')
        right,_,_ = self.xinghai('22048')
        with patch.object(fetcher,'_approved_host',return_value=pc.XINGHAI_HOST), patch.object(fetcher,'_get',return_value=('{}','6'*64)) as network:
            fetcher.regional_post(left)
            fetcher.regional_post(right)
            fetcher.regional_post(left)
        self.assertEqual([call.kwargs['form'] for call in network.call_args_list],[b'programId=22047',b'programId=22048'])
        with self.assertRaisesRegex(ValueError,'may not redirect'):
            pc.CalendarRedirects(pc.XINGHAI_HOST).redirect_request(Request(pc.XINGHAI_DETAIL,data=b'programId=22047'),
                None,302,'Found',{},pc.XINGHAI_DETAIL)

    def test_long_term_page_flags_only_future_expired_verifications(self):
        class PublicPage:
            def hero(self,*args): return ''
            def output(self,path,title,description,body,**kwargs): self.body = body
        _, future, _ = self.xinghai('22047')
        future = {**future,'starts':['2027-01-06T20:00+08:00']}
        _, past, _ = self.xinghai('22048')
        page = PublicPage()
        pc.build_programme_archive(page,[past,future],pc.snapshot_time('2026-12-25'))
        upcoming_body,earlier_body = page.body.split('<h2>往期公告</h2>')
        self.assertIn(future['id'],upcoming_body)
        self.assertIn('距离上次核对已超过 14 天',upcoming_body)
        self.assertIn(past['id'],earlier_body)
        self.assertNotIn('距离上次核对已超过 14 天',earlier_body)


if __name__=='__main__':unittest.main()
