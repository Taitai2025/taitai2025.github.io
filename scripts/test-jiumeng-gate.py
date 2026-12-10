#!/usr/bin/env python3
"""Verify that the public site contains a password portal, not a hidden catalogue."""
from html.parser import HTMLParser
import json
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tempfile
from types import SimpleNamespace
import unittest

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / 'scripts'))
import jiumeng_full_scores as portal


class Page(HTMLParser):
    def __init__(self, text):
        super().__init__()
        self.elements = []
        self.text = []
        self.feed(text)

    def handle_starttag(self, tag, attrs):
        self.elements.append((tag, dict(attrs)))

    def handle_data(self, data):
        self.text.append(data)

    def select(self, tag):
        return [attrs for kind, attrs in self.elements if kind == tag]


class PortalTests(unittest.TestCase):
    def test_password_cannot_submit_before_the_local_listener_is_ready(self):
        page = Page(portal.render_gate())
        self.assertEqual(page.select('form'), [{'data-jm-gate': None, 'novalidate': None}])
        fields = page.select('input')
        self.assertEqual(len(fields), 1)
        self.assertNotIn('name', fields[0])
        self.assertEqual(fields[0]['type'], 'password')
        self.assertEqual(fields[0]['autocomplete'], 'off')
        self.assertIn('disabled', fields[0])
        self.assertIn('required', fields[0])
        self.assertNotIn('value', fields[0])
        self.assertIn('disabled', page.select('button')[0])
        self.assertEqual(page.select('script'), [{'type': 'module', 'src': portal.VAULT_ROOT + 'vault-app.mjs'}])
        self.assertTrue(page.select('noscript'))

    def test_source_notice_and_up_contact_do_not_claim_authorization(self):
        page = Page(portal.render_gate())
        text = ''.join(page.text)
        for statement in ['仅供内部参考', '曲谱同步素材来自久梦quq', '联系UP主久梦quq', '谱子获取途径及使用详情',
                          '作品权利归相关权利人所有', '请勿公开转发']:
            self.assertIn(statement, text)
        self.assertTrue(any(a.get('href') == 'https://space.bilibili.com/520186738/' for a in page.select('a')))
        self.assertNotRegex(text, r'已获.*授权|官方授权')

    def test_generator_needs_no_private_catalogue_and_marks_portal_noindex(self):
        calls = []
        site = SimpleNamespace(SCORES=ROOT / 'scores', output=lambda *args, **kwargs: calls.append((args, kwargs)))
        portal.build(site)
        args, kwargs = calls[0]
        self.assertEqual(args[0], portal.ROUTE)
        self.assertFalse(kwargs['index'])
        self.assertNotIn('script', kwargs)
        self.assertNotIn('extra_script', kwargs)
        self.assertNotRegex(args[3], r'BV[A-Za-z0-9]{10}|releases/download/|data-score-id|jfs-results')
        self.assertNotRegex(args[3], r'chatgpt\.site|/internal/|auth/login')
        self.assertIn('type="module"', args[3])

    def test_public_data_and_old_reader_assets_are_not_shipped(self):
        for name in ['catalog.json', 'metadata-corrections.json', 'catalog.js', 'preview.js']:
            self.assertFalse((ROOT / 'scores/library/jiumeng' / name).exists(), name)
        html = (ROOT / 'scores/library/jiumeng/index.html').read_text()
        self.assertNotRegex(html, r'BV[A-Za-z0-9]{10}|releases/download/|data-score-id|jfs-results')
        page = Page(html)
        self.assertTrue(any(meta.get('name') == 'robots' and 'noindex' in meta.get('content', '') for meta in page.select('meta')))
        self.assertFalse(page.select('iframe'))

    def test_search_has_one_generic_card_and_no_individual_pdf_records(self):
        site = SimpleNamespace(filter_attr=lambda *args, **kwargs: '', card=lambda *args, **kwargs: (args, kwargs))
        cards = list(portal.search_cards(site))
        self.assertEqual(len(cards), 1)
        self.assertEqual(cards[0][0][2], portal.ROUTE)
        html = (ROOT / 'scores/search/index.html').read_text()
        self.assertNotRegex(html, r'BV[A-Za-z0-9]{10}|jiumeng/\?q=|jiumeng-full-scores-')
        self.assertIn('久梦总谱 · 内部参考', html)

    def test_sitemaps_omit_internal_entry_and_keep_independent_public_video_directory(self):
        for path in ['sitemap.xml', 'scores/sitemap.xml']:
            text = (ROOT / path).read_text()
            self.assertNotIn('<loc>https://taitai2025.github.io' + portal.ROUTE + '</loc>', text)
            self.assertIn('/scores/sources/jiumeng-quq/', text)
        videos = json.loads((ROOT / 'scores/sources/jiumeng-quq/catalog.json').read_text())
        ids = [video['id'] for video in videos['videos']]
        self.assertTrue(ids)
        self.assertEqual(len(ids), len(set(ids)))
        self.assertTrue(all(not video.get('scoreFileAvailable') for video in videos['videos']))
        html = (ROOT / 'scores/sources/jiumeng-quq/index.html').read_text(encoding='utf-8')
        self.assertEqual(set(re.findall(r'data-video-id="(BV[A-Za-z0-9]{10})"', html)), set(ids))

    def test_exporter_refuses_to_put_full_data_back_in_the_public_repository(self):
        with tempfile.TemporaryDirectory() as scratch:
            work = Path(scratch)
            (work / 'space_inventory.json').write_text('{"items": []}')
            (work / 'corrections.json').write_text('{}')
            output = ROOT / 'scores/library/jiumeng/catalog.json'
            result = subprocess.run([sys.executable, str(ROOT / 'scripts/prepare-jiumeng-catalog.py'),
                '--workspace', str(work), '--output', str(output), '--date', '2026-12-02',
                '--corrections', str(work / 'corrections.json')], capture_output=True, text=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn('outside the public website repository', result.stderr)
            self.assertFalse(output.exists())

    def test_reader_generation_is_inert_and_cannot_write_plaintext_into_public_repo(self):
        generator = runpy.run_path(str(ROOT / 'scripts/generate-jiumeng-vault-reader.py'))
        fixture = synthetic_catalogue()
        html = generator['render'](fixture)
        page = Page(html)
        self.assertEqual(len([tag for tag in page.select('li') if 'data-score-id' in tag]), 55)
        self.assertEqual(len([tag for tag in page.select('button') if 'data-jm-preview' in tag]), 55)
        self.assertEqual(len([tag for tag in page.select('button') if 'data-jm-download' in tag]), 55)
        for kind in ['script', 'style', 'link', 'iframe', 'object', 'embed', 'html', 'body']:
            self.assertFalse(page.select(kind), kind)
        self.assertNotRegex(html, r'chatgpt\.site|/internal/|releases/download/')
        with tempfile.TemporaryDirectory() as scratch:
            source = Path(scratch) / 'catalogue.json'
            source.write_text(json.dumps(fixture))
            output = ROOT / 'scores/library/jiumeng/forbidden-reader.html'
            result = subprocess.run([sys.executable, str(ROOT / 'scripts/generate-jiumeng-vault-reader.py'),
                '--catalogue', str(source), '--output', str(output)], capture_output=True, text=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn('outside the public repository', result.stderr)
            self.assertFalse(output.exists())

    def test_local_unlock_filtering_range_preview_and_lock_cleanup(self):
        generator = runpy.run_path(str(ROOT / 'scripts/generate-jiumeng-vault-reader.py'))
        fixture = {'gate': portal.render_gate(), 'html': generator['render'](synthetic_catalogue())}
        result = subprocess.run(['node', '--input-type=module', '-e', NODE_UI_TEST], cwd=ROOT,
            input=json.dumps(fixture), capture_output=True, text=True, timeout=35)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn('PASS local vault UI', result.stdout)


def synthetic_catalogue():
    return {'passwordProtected': True, 'updatedAt': '2026-12-02',
        'collections': [{'id': 'example', 'title': '合成测试合集'}],
        'items': [{'id': f'BV{n:010d}', 'title': f'合成示例 {n + 1}', 'composer': '测试署名',
            'ensemble': '测试编制', 'pages': n + 2, 'bytes': 9 * 1024 * 1024,
            'resolution': '1080P', 'sourceUrl': f'https://www.bilibili.com/video/BV{n:010d}/',
            'pdfUrl': f'https://github.com/Taitai2025/taitai2025.github.io/releases/download/synthetic-test/example-{n}.pdf',
            'collections': [{'id': 'example', 'sequence': str(n + 1)}], 'sha256': '0' * 64}
            for n in range(55)]}


NODE_UI_TEST = r'''
import assert from 'node:assert/strict';
import fs from 'node:fs';
import {pathToFileURL} from 'node:url';
import {JSDOM} from 'jsdom';
const fixture = JSON.parse(fs.readFileSync(0, 'utf8'));
const root = pathToFileURL(process.cwd() + '/scores/library/jiumeng/vault/');
const {initVaultApp, readerFragment, SESSION_MILLISECONDS} = await import(new URL('vault-app.mjs', root));
const {initCatalogue} = await import(new URL('catalog.js', root));
const {createPdfPreview} = await import(new URL('preview.mjs', root));
const dom = new JSDOM(fixture.gate, {url:'https://taitai2025.github.io/scores/library/jiumeng/'});
const {window} = dom, {document} = window;
const flush = () => new Promise(resolve => setTimeout(resolve, 0));
const until = async predicate => { for (let n=0;n<30&&!predicate();n++) await flush(); assert.ok(predicate()); };
const ids = [...fixture.html.matchAll(/data-score-id="([^"]+)"/g)].map(match => match[1]);
const files = Object.fromEntries(ids.map(id => [id, {bytes:9*1024*1024,sha256:'0'.repeat(64)}]));
const input = document.getElementById('jfs-access-password');
const submit = document.querySelector('button[type="submit"]');
const gate = document.querySelector('[data-jm-gate-panel]');
const mount = document.getElementById('jm-reader');
const form = document.querySelector('[data-jm-gate]');
assert.ok(input.disabled && submit.disabled);
let calls=0, previewCalls=[], previewDisposed=0, readerDisposed=0, downloaded=0;
window.fetch = async (url, options) => {
  calls++;
  assert.ok(url.endsWith('/catalog.enc.json'));
  assert.equal(options.body, undefined);
  assert.equal(input.value, '');
  assert.equal(options.credentials, 'omit');
  return {ok:true,text:async ()=>'{}'};
};
const app = await initVaultApp({window,document,dependencies:{
  decryptCatalogue:async password => { if(password!=='public-demo-password') throw Error('fixture'); return {html:fixture.html,files}; },
  initCatalogue,
  createPdfPreview:()=>({open:record=>previewCalls.push(record.id),dispose:()=>{previewDisposed++;}}),
  createVaultFileReader:()=>({dispose(){readerDisposed++;}}),
  downloadPdf:async (reader,options)=>{downloaded++; await new Promise((resolve,reject)=>options.signal.addEventListener('abort',()=>reject(new Error('cancelled')),{once:true}));},
}});
assert.equal(calls,0,'no catalogue request before submission');
assert.ok(!input.disabled && !submit.disabled);
input.value='wrong-demo-password';
form.dispatchEvent(new window.Event('submit',{cancelable:true}));
await until(()=>!submit.disabled);
assert.equal(input.value,''); assert.equal(mount.children.length,0);
input.value='public-demo-password';
form.dispatchEvent(new window.Event('submit',{cancelable:true}));
await until(()=>gate.hidden);
assert.equal(mount.querySelectorAll('[data-score-id]').length,24);
mount.querySelector('[data-jfs-next]').click();
assert.equal(mount.querySelector('[data-score-id]').dataset.scoreId,ids[24]);
const query=mount.querySelector('input[name="q"]');
query.value=ids[54];query.dispatchEvent(new window.Event('input',{bubbles:true}));
assert.equal(mount.querySelectorAll('[data-score-id]').length,1);
mount.querySelector('[data-jm-preview]').click();
assert.deepEqual(previewCalls,[ids[54]]);
mount.querySelector('[data-jm-download]').click();await until(()=>downloaded===1);
mount.querySelector('[data-jm-lock]').click();await flush();
assert.equal(mount.children.length,0);assert.ok(!gate.hidden);assert.equal(input.value,'');
assert.equal(window.location.search,'');assert.equal(previewDisposed,1);assert.ok(readerDisposed>=1);
assert.equal(SESSION_MILLISECONDS,8*60*60*1000);
input.value='public-demo-password';form.dispatchEvent(new window.Event('submit',{cancelable:true}));await until(()=>gate.hidden);
const actualNow=Date.now;Date.now=()=>actualNow()+SESSION_MILLISECONDS+1;
document.dispatchEvent(new window.Event('visibilitychange'));Date.now=actualNow;
assert.equal(mount.children.length,0);assert.ok(!gate.hidden);assert.equal(previewDisposed,2);
const fileMap=new Map(Object.entries(files));
for(const addition of ['<script>throw 1</script>','<img src="https://example.com/">','<div onclick="throw 1"></div>','<a href="https://example.com/">x</a>']) {
  assert.throws(()=>readerFragment(fixture.html+addition,fileMap,document));
}
app.dispose();

window.HTMLDialogElement.prototype.showModal=function(){this.setAttribute('open','');};
window.HTMLDialogElement.prototype.close=function(){this.removeAttribute('open');this.dispatchEvent(new window.Event('close'));};
let ranges=[],rangeTransport,parameters,loadingTask,destroyed=0,pages=[],cleaned=0,disposed=0;
const pdf={numPages:3,getPage:async n=>{
  pages.push(n);return {getViewport:({scale})=>({width:100*scale,height:200*scale}),
    render:()=>({promise:Promise.resolve(),cancel(){}}),cleanup(){cleaned++;}};
}};
class RangeTransport{constructor(length,initial,complete){assert.equal(length,9*1024*1024);assert.equal(initial.length,65536);assert.equal(complete,true);rangeTransport=this;}onDataRange(begin,data){this.last={begin,data};}}
const pdfjs={version:'6.5.438',PDFDataRangeTransport:RangeTransport,AnnotationMode:{DISABLE:0},PasswordResponses:{INCORRECT_PASSWORD:2},
  getDocument(options){
    parameters=options;let resolve,reject;
    const promise=new Promise((yes,no)=>{resolve=yes;reject=no;});
    loadingTask={promise,destroy:async()=>{destroyed++;reject(new Error('closed'));}};
    queueMicrotask(()=>loadingTask.onPassword(password=>{assert.equal(password,'public-pdf-demo');resolve(pdf);},1));
    return loadingTask;
  }};
const preview=createPdfPreview({window,document,onDownload:()=>{},dependencies:{pdfjs,
  createVaultFileReader:()=>({readRange:async(begin,end)=>{ranges.push([begin,end]);return new Uint8Array(end-begin);},dispose(){disposed++;}})}});
const opener=document.createElement('button');document.body.append(opener);
const opening=preview.open({id:ids[0],title:'无敏感内容的合成 PDF',descriptor:files[ids[0]]},opener);
await until(()=>document.querySelector('[data-password-form]')?.hidden===false);
const pdfPassword=document.getElementById('jm-pdf-password');
pdfPassword.value='public-pdf-demo';
document.querySelector('[data-password-form]').dispatchEvent(new window.Event('submit',{cancelable:true}));
await opening;
assert.equal(pdfPassword.value,'');
assert.equal(parameters.disableStream,true);assert.equal(parameters.disableAutoFetch,true);
assert.equal(parameters.url,undefined);assert.equal(parameters.data,undefined);
assert.deepEqual(ranges[0],[0,65536]);
rangeTransport.requestDataRange(8388608,8388672);await flush();
assert.deepEqual(ranges[1],[8388608,8388672]);assert.equal(rangeTransport.last.data.length,64);
document.querySelector('[data-next]').click();await until(()=>pages.includes(2));await flush();
const zoom=document.querySelector('[data-zoom]');zoom.value='2';zoom.dispatchEvent(new window.Event('change'));await flush();await flush();
const canvas=document.querySelector('canvas');assert.ok(canvas.width*canvas.height<=8388608);assert.equal(document.querySelectorAll('canvas').length,1);
preview.close();assert.equal(document.querySelector('.jm-pdf-dialog'),null);assert.ok(disposed>=1);assert.ok(destroyed>=1);assert.equal(canvas.width,1);assert.ok(cleaned>=1);
preview.dispose();
let waiting=false,cancelled=0;
const pendingPreview=createPdfPreview({window,document,dependencies:{pdfjs,
  createVaultFileReader:(descriptor,{signal})=>({readRange:()=>new Promise((resolve,reject)=>{waiting=true;signal.addEventListener('abort',()=>reject(new Error('aborted')),{once:true});}),dispose(){cancelled++;}})}});
const pendingOpen=pendingPreview.open({id:ids[0],descriptor:files[ids[0]]},opener);
await until(()=>waiting);pendingPreview.close();await pendingOpen;
assert.equal(document.querySelector('.jm-pdf-dialog'),null);assert.ok(cancelled>=1);pendingPreview.dispose();dom.window.close();
console.log('PASS local vault UI: inert markup, lazy unlock, password clearing, filters, download cancellation, bounded range preview, PDF password, navigation, zoom, disposal.');
'''


if __name__ == '__main__':
    unittest.main(verbosity=2)
