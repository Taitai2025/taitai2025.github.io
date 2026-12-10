from pathlib import Path
import copy, importlib.util, json, subprocess, sys, tempfile, unittest
from datetime import datetime, timedelta
sys.dont_write_bytecode = True
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import performance_calendar as calendar
import performance_calendar_review as review

def event(**changes):
    row={'id':'event-test','sourceId':'manual-source','sourceName':'测试场馆','sourceUrl':'https://example.org/concert',
         'title':'民族管弦乐音乐会','city':'北京','venue':'测试音乐厅','starts':['2026-12-18T19:30+08:00'],
         'performer':'测试民族乐团','kind':'民族管弦乐','reviewState':'source-verified',
         'verifiedAt':'2026-11-30T18:00:00+08:00','firstVerifiedAt':'2026-11-30T18:00:00+08:00',
         'verificationMethod':'official-page-manual','sourceSha256':'','evidence':'test'}
    row.update(changes);return row

def source(**changes):
    row={'id':'manual-source','name':'测试场馆','url':'https://example.org/concert','mode':'manual'}
    row.update(changes);return row

class QueueTests(unittest.TestCase):
    def report(self,events=None,sources=None,as_of='2026-12-14T09:20:00+08:00',**kwargs):
        return review.make_report({'events':events or [event()]},sources or [source()],as_of,**kwargs)
    def test_fourteenth_and_fifteenth_local_day_match_existing_export(self):
        row=event();before='2026-12-14T23:59:59+08:00';after='2026-12-15T00:00:00+08:00'
        a=self.report(as_of=before);b=self.report(as_of=after)
        self.assertEqual(a['queue'][0]['reason'],'expires-before-next-review-window')
        self.assertEqual(b['queue'][0]['reason'],'verification-expired')
        self.assertEqual(a['queue'][0]['expiresAt'],'2026-12-15T00:00:00+08:00')
        self.assertEqual(a['queue'][0]['lastFreshLocalDate'],'2026-12-14')
        self.assertIn('BEGIN:VEVENT',calendar.ical([row],before));self.assertNotIn('BEGIN:VEVENT',calendar.ical([row],after))
    def test_verification_and_asof_offsets_use_beijing_dates(self):
        row=event(verifiedAt='2026-11-30T23:30:00-05:00')
        a=self.report([row],as_of='2026-12-15T16:00:00+00:00')
        self.assertEqual(a['asOf'],'2026-12-16T00:00:00+08:00')
        self.assertEqual(a['queue'][0]['expiresAt'],'2026-12-16T00:00:00+08:00')
        self.assertEqual(a['queue'][0]['reason'],'verification-expired')
    def test_concert_finishes_before_expiry_does_not_create_work(self):
        a=self.report([event(starts=['2026-12-14T19:30+08:00'])])
        self.assertEqual(a['counts']['upcomingProductions'],1);self.assertEqual(a['queue'],[])
    def test_past_and_exactly_opened_sessions_excluded(self):
        a=self.report([event(starts=['2026-12-13T19:30+08:00','2026-12-14T09:20+08:00'])])
        self.assertEqual(a['counts']['upcomingProductions'],0);self.assertEqual(a['queue'],[])
    def test_multisession_only_lists_affected_future_sessions(self):
        row=event(starts=['2026-12-10T19:30+08:00','2026-12-14T19:30+08:00','2026-12-18T19:30+08:00','2026-12-26T19:30+08:00'])
        a=self.report([row]);self.assertEqual(a['queue'][0]['nextStart'],'2026-12-14T19:30+08:00')
        self.assertEqual(a['queue'][0]['affectedStarts'],['2026-12-18T19:30+08:00','2026-12-26T19:30+08:00'])
    def test_shared_source_productions_are_not_deduplicated(self):
        a=event(id='event-a',sourceEntry='第一场');b=event(id='event-b',sourceEntry='第二场',starts=['2026-12-20T19:30+08:00'])
        report=self.report([a,b]);self.assertEqual(len(report['queue']),2)
        self.assertEqual({r['sourceEntry'] for r in report['queue']},{'第一场','第二场'})
    def test_source_needs_review_counts_even_with_recent_verification(self):
        row=event(verifiedAt='2026-12-14T08:00:00+08:00',reviewState='needs-review')
        report=self.report([row]);self.assertEqual(report['counts']['currentlyNeedsReview'],1)
        self.assertEqual(report['queue'][0]['reason'],'source-needs-review')
    def test_ticketing_status_and_errors_remain_distinct(self):
        row=event(sourceChannel='ticketing',reviewState='needs-review');d={'events':[row],'sources':[{'id':'manual-source','state':'unavailable','errors':[{'reason':'captcha; no successful read'}]}]}
        report=review.make_report(d,[source(mode='verify')],'2026-12-14T09:20:00+08:00')
        self.assertEqual(report['queue'][0]['sourceChannel'],'ticketing');self.assertIn('售票方公告',review.markdown(report))
        self.assertEqual(report['queue'][0]['latestReadErrors'],d['sources'][0]['errors'])
    def test_urgent_occurrences_precede_distant_concerts(self):
        far=event(id='event-far',starts=['2027-02-20T19:30+08:00']);soon=event(id='event-soon')
        report=self.report([far,soon]);self.assertEqual([r['eventId'] for r in report['queue']],['event-soon','event-far'])
        self.assertEqual([r['urgentWithinWindow'] for r in report['queue']],[True,False])
    def test_manual_weekly_job_does_not_remove_queue_or_renew_data(self):
        d={'events':[event()]};sources=[source()]
        def forbidden(url):raise AssertionError('No network expected')
        refreshed=calendar.update_records(d,sources,forbidden,'2026-12-14T09:20:00+08:00')
        report=review.make_report(refreshed,sources,'2026-12-14T09:20:00+08:00')
        self.assertEqual(report['queue'][0]['verifiedAt'],'2026-11-30T18:00:00+08:00')
        self.assertEqual(report['counts']['manualExpiresWithinWindow'],1)
    def test_successful_manual_review_restores_existing_export_then_leaves_queue(self):
        old=event();now='2026-12-15T10:00:00+08:00'
        self.assertNotIn('BEGIN:VEVENT',calendar.ical([old],now))
        # A human actually confirmed facts in this fixture; the queue itself makes no mutation.
        renewed={**old,'verifiedAt':now,'lastAttemptAt':now,'reviewState':'source-verified'}
        self.assertIn('BEGIN:VEVENT',calendar.ical([renewed],now));self.assertEqual(self.report([renewed],as_of=now)['queue'],[])
    def test_input_objects_unchanged_and_naive_clock_rejected(self):
        d={'events':[event()]};s=[source()];before=copy.deepcopy((d,s));review.make_report(d,s,'2026-12-14T09:20:00+08:00');self.assertEqual((d,s),before)
        with self.assertRaises(ValueError):review.make_report(d,s,'2026-12-14T09:20:00')
        with self.assertRaises(ValueError):review.make_report(d,s,'2026-12-14T09:20:00+08:00',0)
    def test_cli_outputs_reports_only_and_rejects_input_overwrite(self):
        with tempfile.TemporaryDirectory() as tmp:
            folder=Path(tmp);data=folder/'data.json';sources=folder/'sources.json';j=folder/'queue.json';m=folder/'queue.md'
            calendar.write_json(data,{'events':[event()]});calendar.write_json(sources,{'sources':[source()]});before=(data.read_bytes(),sources.read_bytes())
            cmd=[sys.executable,'-B',str(HERE/'performance_calendar_review.py'),'--data',str(data),'--sources',str(sources),'--as-of','2026-12-14T09:20:00+08:00']
            result=subprocess.run([*cmd,'--json',str(j),'--markdown',str(m)],capture_output=True,text=True,encoding='utf-8')
            self.assertEqual(result.returncode,0,result.stderr);self.assertEqual(json.loads(j.read_text(encoding='utf-8'))['counts']['queuedProductions'],1);self.assertIn('打开原公告',m.read_text(encoding='utf-8'))
            result=subprocess.run([*cmd,'--json',str(data)],capture_output=True,text=True,encoding='utf-8');self.assertNotEqual(result.returncode,0)
            self.assertEqual((data.read_bytes(),sources.read_bytes()),before)
    def test_report_escapes_markup_and_keeps_entry_hint(self):
        row=event(title='<script>x</script> | [title]',sourceEntry='第一场|<b>')
        rendered=review.markdown(self.report([row]));self.assertNotIn('<script>',rendered);self.assertIn('第一场\\|&lt;b&gt;',rendered)
        self.assertIn('核对后再更新演出记录',rendered)

if __name__=='__main__':unittest.main()
