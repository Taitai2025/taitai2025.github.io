#!/usr/bin/env python3
"""Verify that the public site contains a password portal, not a hidden catalogue."""
from html.parser import HTMLParser
import json
from pathlib import Path
import re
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
    def test_native_password_submission_has_one_field_and_the_owned_destination(self):
        page = Page(portal.render_gate())
        self.assertEqual(page.select('form'), [{'method': 'post', 'action': portal.PREVIEW_ORIGIN + '/auth/login'}])
        fields = page.select('input')
        self.assertEqual(len(fields), 1)
        self.assertEqual(fields[0]['name'], 'password')
        self.assertEqual(fields[0]['type'], 'password')
        self.assertEqual(fields[0]['autocomplete'], 'current-password')
        self.assertIn('required', fields[0])
        self.assertNotIn('value', fields[0])
        self.assertFalse(page.select('script'))

    def test_source_notice_and_up_contact_do_not_claim_authorization(self):
        page = Page(portal.render_gate())
        text = ''.join(page.text)
        for statement in ['仅供内部参考', '曲谱同步素材来自久梦quq', '联系UP主久梦quq',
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
        self.assertEqual(len(videos['videos']), 107)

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


if __name__ == '__main__':
    unittest.main(verbosity=2)
