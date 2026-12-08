"""Offline fixtures only; no untrusted Python/JS is imported or executed."""
import copy
import io
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
import unittest
from types import SimpleNamespace
from unittest.mock import patch
import zlib
sys.dont_write_bytecode=True
import orchestra_contributions as c
import campus_repertoire as repertoire
import orchestra_showcase as showcase
import campus_events

class ContributionTests(unittest.TestCase):
    def folder(self):
        ctx=tempfile.TemporaryDirectory(prefix='contribution-test-',dir=c.ROOT.parent)
        self.addCleanup(ctx.cleanup);root=Path(ctx.name).resolve();self.assertTrue(root.is_relative_to(c.ROOT.parent.resolve()));return root
    def fixture(self,root,slug='test-orchestra',state='ready',event=False):
        base=root/c.DIRECTORY/slug;base.mkdir(parents=True)
        profile={'schemaVersion':1,'orchestraSlug':slug,'state':state,'name':'测试夹具乐团','university':'测试夹具高校','country':'中国','city':'测试城市','summary':'仅限自动化测试，不发布。','intro':['仅限离线测试的介绍。'],'sections':['吹管'],'sourceLinks':[{'label':'测试公开来源','url':'https://example.edu/orchestra'}],'officialLinks':[],'credit':'测试夹具','updatedOn':'2026-11-30'}
        events={'schemaVersion':1,'orchestraSlug':slug,'events':[]};media={'schemaVersion':1,'orchestraSlug':slug,'media':[]}
        if event:events['events']=[{'id':slug+'-fixture','title':'不发布的测试活动','date':'2026-11-30','dateLabel':'测试日期','time':'19:00','city':'测试城市','venue':'测试场地','status':'scheduled','description':'测试正文。','programmeStatus':'selection','programme':[{'title':'测试曲目','composer':'测试作者'}],'sourceLinks':[{'label':'测试公告','url':'https://example.edu/concert'}],'mediaIds':[]}]
        self.write(base,profile,events,media);return base,profile,events,media
    def write(self,base,*values):
        for name,value in zip(['profile.json','events.json','media.json'],values):(base/name).write_text(json.dumps(value,ensure_ascii=False),encoding='utf-8')
    def test_drafts_do_not_appear_and_ready_content_is_escaped(self):
        root=self.folder();base,p,e,m=self.fixture(root,state='draft',event=True)
        record=c.load_all(root)['test-orchestra'];self.assertEqual(c.detail_section(record),'')
        p['state']='ready';p['intro']=['<script>not executed</script>'];self.write(base,p,e,m)
        rendered=c.detail_section(c.load_all(root)['test-orchestra'])
        self.assertIn('&lt;script&gt;',rendered);self.assertNotIn('<script>',rendered)
        self.assertIn('测试场地',rendered);self.assertIn('已公布部分曲目',rendered);self.assertIn('测试曲目',rendered)
    def test_slug_mismatch_and_private_url_rejected(self):
        root=self.folder();base,p,e,m=self.fixture(root)
        p['orchestraSlug']='other-orchestra';self.write(base,p,e,m)
        with self.assertRaisesRegex(ValueError,'slug'):c.load_all(root)
        p['orchestraSlug']='test-orchestra';p['sourceLinks'][0]['url']='https://example.edu/article?access_token=not-public';self.write(base,p,e,m)
        with self.assertRaisesRegex(ValueError,'临时授权'):c.load_all(root)
    def test_media_must_be_registered_approved_and_actual_dimensions(self):
        root=self.folder();base,p,e,m=self.fixture(root,event=True);(base/'media').mkdir()
        def chunk(t,b):return struct.pack('>I',len(b))+t+b+struct.pack('>I',zlib.crc32(t+b)&0xffffffff)
        raw=b'\x89PNG\r\n\x1a\n'+chunk(b'IHDR',struct.pack('>IIBBBBB',2,3,8,2,0,0,0))+chunk(b'IDAT',zlib.compress((b'\0'+b'\xff\0\0'*2)*3))+chunk(b'IEND',b'')
        (base/'media/poster.png').write_bytes(raw)
        with self.assertRaisesRegex(ValueError,'未登记'):c.load_all(root)
        mid='test-orchestra-poster';eid=e['events'][0]['id'];e['events'][0]['mediaIds']=[mid]
        m['media']=[{'id':mid,'kind':'poster','url':'media/poster.png','caption':'测试海报','credit':'测试夹具','sourceUrl':'https://example.edu/concert','rights':'测试图像由测试代码生成，不是实际海报。','publicDisplayApproved':True,'eventIds':[eid],'width':2,'height':3}]
        self.write(base,p,e,m);record=c.load_all(root)['test-orchestra'];self.assertIn('<img',c.detail_section(record))
        m['media'][0]['width']=99;self.write(base,p,e,m)
        with self.assertRaisesRegex(ValueError,'尺寸与文件不符'):c.load_all(root)
        m['media'][0]['width']=2;m['media'][0]['publicDisplayApproved']=False;self.write(base,p,e,m)
        with self.assertRaisesRegex(ValueError,'未确认可公开'):c.load_all(root)
    def test_no_guessing_programme_or_cross_event_media(self):
        root=self.folder();base,p,e,m=self.fixture(root,event=True)
        e['events'][0]['programmeStatus']='not-announced';self.write(base,p,e,m)
        with self.assertRaisesRegex(ValueError,'猜测曲目'):c.load_all(root)
        e['events'][0]['programmeStatus']='selection';e['events'][0]['mediaIds']=['another-orchestra-poster'];self.write(base,p,e,m)
        with self.assertRaisesRegex(ValueError,'归属'):c.load_all(root)
    def test_link_only_media_is_not_embedded(self):
        root=self.folder();base,p,e,m=self.fixture(root,event=True);eid=e['events'][0]['id'];mid='test-orchestra-linked-poster'
        e['events'][0]['mediaIds']=[mid];m['media']=[{'id':mid,'kind':'poster','url':'https://example.edu/poster.jpg','caption':'只链接原站','credit':'原站','sourceUrl':'https://example.edu/concert','rights':'仅引用原始公开入口，未申请转载。','publicDisplayApproved':False,'eventIds':[eid]}];self.write(base,p,e,m)
        rendered=c.detail_section(c.load_all(root)['test-orchestra']);self.assertNotIn('<img',rendered);self.assertIn('https://example.edu/poster.jpg',rendered)
    def test_workbench_only_lists_ready_groups_and_campus_calendar_is_separate(self):
        root=self.folder();base,p,e,m=self.fixture(root,state='draft',event=True)
        output=[];api=SimpleNamespace(output=lambda *a,**k:output.append((a,k)),hero=lambda *a:'<h1>'+a[1]+'</h1>',anchor=lambda url,label,cls:f'<a href="{url}">{label}</a>')
        c.build(api,c.load_all(root));self.assertEqual([a[0] for a,k in output],['/scores/campus-events/'])
        p['state']='ready';self.write(base,p,e,m);output.clear();c.build(api,c.load_all(root))
        self.assertEqual([a[0] for a,k in output],['/scores/orchestras/workbench/','/scores/campus-events/'])
        self.assertIn('测试夹具乐团',output[0][0][3])
        self.assertNotIn('/scores/events/',[a[0] for a,k in output])

    def test_new_group_showcase_has_cover_and_valid_chapter_links(self):
        root=self.folder()
        base,p,e,m=self.fixture(root,event=True)
        cover_id='test-orchestra-cover'
        eid=e['events'][0]['id']
        p.update(aliases=['测试乐团'],coverMediaId=cover_id)
        e['events'][0]['mediaIds']=[cover_id]
        m['media']=[{'id':cover_id,'kind':'photo','url':'https://example.edu/stage.webp',
                    'caption':'演出现场', 'credit':'测试来源',
                    'sourceUrl':'https://example.edu/concert','rights':'仅限测试',
                    'publicDisplayApproved':True,'eventIds':[eid],'width':1200,'height':800}]
        self.write(base,p,e,m)
        record=c.load_all(root)['test-orchestra']
        api=SimpleNamespace(BASE='https://example.edu',TITLE='测试社区')
        with patch.object(showcase,'emit') as emit:
            showcase.emit_contribution_detail(api,'test-orchestra',record)
        _, route, _, _, html, schema, hero = emit.call_args.args
        self.assertIn('<a href="/scores/">测试社区</a>',html)
        page, group, trail = schema['@graph']
        self.assertEqual(page['name'],'测试夹具乐团｜测试社区')
        self.assertEqual(group['name'],'测试夹具乐团')
        self.assertEqual(trail['itemListElement'][0]['name'],'测试社区')
        self.assertEqual(route,'/scores/orchestras/test-orchestra/')
        self.assertEqual(hero['src'],'https://example.edu/stage.webp')
        self.assertIn('class="orchestra-detail-hero"',html)
        self.assertIn('class="orchestra-photo-story orchestra-hero-photo"',html)
        self.assertIn('aria-label="本页章节"',html)
        for anchor in ('member-contribution','performances','sources'):
            self.assertEqual(html.count(f'id="{anchor}"'),1)
            self.assertIn(f'href="#{anchor}"',html)
        self.assertIn(f'id="{eid}"',html)
        self.assertIn('测试场地',html)

    def test_member_can_choose_an_approved_directory_photo(self):
        root=self.folder();base,p,e,m=self.fixture(root);mid='test-orchestra-cover'
        p['country']='测试地区';p['coverMediaId']=mid
        m['media']=[{'id':mid,'kind':'photo','url':'https://example.edu/stage.webp','caption':'离线测试图片说明',
                     'credit':'测试夹具','sourceUrl':'https://example.edu/credits','rights':'测试记录',
                     'publicDisplayApproved':False,'eventIds':[]}]
        self.write(base,p,e,m)
        with self.assertRaisesRegex(ValueError,'封面需登记'):
            c.load_all(root)
        m['media'][0]['publicDisplayApproved']=True;self.write(base,p,e,m)
        group=c.load_all(root)['test-orchestra']
        card=showcase.contribution_card('test-orchestra',group,{},3)
        self.assertIn('data-country="测试地区"',card)
        self.assertIn('src="https://example.edu/stage.webp"',card)
        self.assertIn('alt="离线测试图片说明"',card)
        self.assertIn('class="orchestra-image-label"',card)
        self.assertIn('aria-label="走进测试夹具乐团"',card)
        self.assertIn('class="orchestra-number">03</span>',card)
        p['coverMediaId']=None;self.write(base,p,e,m)
        card=showcase.contribution_card('test-orchestra',c.load_all(root)['test-orchestra'],{},3)
        self.assertIn('orchestra-directory-card-text',card)
        self.assertNotIn('<img',card)
    def test_campus_concert_offset_and_legacy_time(self):
        root=self.folder();base,p,e,m=self.fixture(root,event=True)
        row=e['events'][0]
        baseline=c.detail_section(c.load_all(root)['test-orchestra'])
        self.assertIn('<time datetime="2026-11-30">2026-11-30 19:00</time>',baseline)
        row['utcOffset']='+05:30';self.write(base,p,e,m)
        rendered=c.detail_section(c.load_all(root)['test-orchestra'])
        self.assertIn('datetime="2026-11-30T19:00+05:30"',rendered)
        self.assertIn('UTC+05:30',rendered)
        for bad in ('+14:01','-00:00','UTC+08:00','+8:00',8):
            row['utcOffset']=bad;self.write(base,p,e,m)
            with self.assertRaisesRegex(ValueError,'utcOffset'):c.load_all(root)
        row['utcOffset']='-04:00';row['date']=None;self.write(base,p,e,m)
        with self.assertRaisesRegex(ValueError,'utcOffset'):c.load_all(root)

    def test_campus_feeds_use_local_dates_and_stable_uids(self):
        root=self.folder();base,p,e,m=self.fixture(root,event=True)
        timed=e['events'][0];timed['utcOffset']='-08:00'
        uncertain=copy.deepcopy(timed);uncertain.update(id='test-orchestra-date-only',date='2026-12-02',time=None,utcOffset=None)
        withdrawn=copy.deepcopy(timed);withdrawn.update(id='test-orchestra-postponed',date='2026-12-03',status='postponed')
        unknown=copy.deepcopy(timed);unknown.update(id='test-orchestra-no-date',date=None,time=None,utcOffset=None)
        e['events']=[timed,uncertain,withdrawn,unknown]
        self.write(base,p,e,m)
        ready=c.load_all(root)
        files=campus_events.write_feeds(root,ready)
        self.assertEqual(set(files),{campus_events.CALENDAR,campus_events.ensemble_feed('test-orchestra')})
        payload=(root/campus_events.CALENDAR.lstrip('/')).read_bytes()
        self.assertTrue(all(len(line)<=75 for line in payload.split(b'\r\n')))
        calendar=payload.decode().replace('\r\n ', '')
        self.assertEqual(calendar.count('BEGIN:VEVENT'),3)
        self.assertIn('DTSTART:20261201T030000Z',calendar)
        self.assertIn('DTSTART;VALUE=DATE:20261202',calendar)
        self.assertIn('STATUS:CANCELLED',calendar)
        self.assertIn('UID:test-orchestra-fixture@taitai2025.github.io',calendar)
        self.assertNotIn('test-orchestra-no-date',calendar)
        html=campus_events.announced(ready,c.event_time_html)
        self.assertIn('data-campus-date="2026-11-30T19:00-08:00"',html)
        self.assertIn('data-campus-date=""',html)
        self.assertNotIn('#test-orchestra-postponed',html)
    def test_ready_programmes_are_indexed_and_keep_primary_sources(self):
        root=self.folder();base,p,e,m=self.fixture(root,event=True)
        row=e['events'][0]
        row['status']='completed'
        unpublished=copy.deepcopy(row);unpublished['id']+='-cancelled';unpublished['status']='cancelled'
        planned=copy.deepcopy(row);planned['id']+='-planned';planned['status']='scheduled'
        entries=copy.deepcopy(row);entries['id']+='-entries';entries['programmeIsSinglePerformance']=False
        e['events'].extend((unpublished,planned,entries))
        self.write(base,p,e,m)
        groups,programmes={},[]
        repertoire.add_contributions(groups,programmes,c.load_all(root))
        self.assertEqual(len(programmes),1)
        card=programmes[0]
        self.assertEqual(card['source'],'/scores/orchestras/test-orchestra/#test-orchestra-fixture')
        self.assertEqual(card['additionalSources'],row['sourceLinks'])
        self.assertEqual(card['items'][0]['composer'],'测试作者')
        self.assertEqual(card['year'],2026)
        self.assertEqual('乐团自主供稿',card['label'])
        p['state']='draft';self.write(base,p,e,m)
        groups,programmes={},[]
        repertoire.add_contributions(groups,programmes,c.load_all(root))
        self.assertFalse(programmes)
    def test_existing_archived_programme_merges_matching_reviewed_update(self):
        root=self.folder();base,p,e,m=self.fixture(root,event=True)
        row=e['events'][0];row['status']='completed';row['programme'].append({'title':'新增曲目'})
        self.write(base,p,e,m)
        saved={'orchestra':'test-orchestra','date':row['date'],'event':'「不发布的测试活动」',
               'items':[{'title':'测试曲目','note':'已有注释','url':'https://example.edu/replay'}],
               'source':'/scores/orchestras/test-orchestra/events/known/#programme'}
        programmes=[saved]
        repertoire.add_contributions({},programmes,c.load_all(root))
        self.assertEqual(len(programmes),1)
        self.assertEqual(saved['source'],'/scores/orchestras/test-orchestra/events/known/#programme')
        self.assertEqual(saved['items'],[{'title':'测试曲目','note':'已有注释','url':'https://example.edu/replay'},
                                         {'title':'新增曲目'}])
        self.assertEqual(saved['additionalSources'][-1]['url'],'https://example.edu/concert')
    def test_programme_pdf_actual_pages_and_encryption(self):
        from pypdf import PdfWriter
        root=self.folder();base,p,e,m=self.fixture(root,event=True);(base/'media').mkdir();mid='test-orchestra-programme';eid=e['events'][0]['id']
        e['events'][0]['mediaIds']=[mid];m['media']=[{'id':mid,'kind':'programme','url':'media/programme.pdf','caption':'离线测试节目单','credit':'测试夹具','sourceUrl':'https://example.edu/concert','rights':'测试代码生成的空白PDF，仅测试。','publicDisplayApproved':True,'eventIds':[eid],'pages':1}]
        writer=PdfWriter();writer.add_blank_page(width=300,height=300);writer.write(base/'media/programme.pdf');self.write(base,p,e,m);c.load_all(root)
        m['media'][0]['pages']=2;self.write(base,p,e,m)
        with self.assertRaisesRegex(ValueError,'页数'):c.load_all(root)
        m['media'][0]['pages']=1;self.write(base,p,e,m);writer.encrypt('offline-fixture-only');writer.write(base/'media/programme.pdf')
        with self.assertRaisesRegex(ValueError,'不收加密PDF'):c.load_all(root)
    def test_git_scope_allows_one_group_but_blocks_other_group_and_code(self):
        root=self.folder();one,p,e,m=self.fixture(root);two,p2,e2,m2=self.fixture(root,'other-orchestra')
        def git(*args):
            r=subprocess.run(['git','-C',str(root),*args],stdout=subprocess.PIPE,stderr=subprocess.PIPE,check=True);return r.stdout.decode().strip()
        git('init','-q');git('add','.')
        def commit():git('-c','user.name=Offline Test','-c','user.email=offline@example.invalid','commit','-qm','offline fixture');return git('rev-parse','HEAD')
        before=commit();p['intro']=['只更新本团。'];self.write(one,p,e,m);git('add','.');head=commit()
        slug,count,record=c.scoped_changes(root,before,head);self.assertEqual(slug,'test-orchestra');self.assertEqual(count,1)
        p2['summary']='改了别团';self.write(two,p2,e2,m2);git('add','.');cross=commit()
        with self.assertRaisesRegex(ValueError,'不可跨团'):c.scoped_changes(root,before,cross)
        (root/'scripts').mkdir();(root/'scripts/never-run.py').write_text('raise RuntimeError("must never execute")');git('add','.');code=commit()
        with self.assertRaisesRegex(ValueError,'只能修改本团'):c.scoped_changes(root,cross,code)

if __name__=='__main__':unittest.main(verbosity=2)
