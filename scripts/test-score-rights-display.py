#!/usr/bin/env python3
"""Offline rights-label and affected-page rendering regression; no PDF reads or writes."""
import ast
import copy
from html import escape
from html.parser import HTMLParser
import json
from pathlib import Path
import sys
import types
import unittest
from unittest.mock import patch
from urllib.parse import urlparse
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import score_publication as publication
import licensed_arrangements
from score_section_search import part_section_aliases

ROOT = Path(__file__).resolve().parent.parent


class Links(HTMLParser):
    def __init__(self, html):
        super().__init__()
        self.values = []
        self.feed(html)

    def handle_starttag(self, tag, attrs):
        if tag == 'a':
            self.values.extend(value for name, value in attrs if name == 'href')


class PageApi:
    def __init__(self):
        self.pages = {}

    @staticmethod
    def anchor(url, label, *args, **kwargs):
        return f'<a href="{escape(url, quote=True)}">{escape(label)}</a>'

    @staticmethod
    def fact_list(pairs):
        return '<dl class="facts">' + ''.join(f'<dt>{escape(k)}</dt><dd>{escape(v)}</dd>' for k, v in pairs) + '</dl>'

    @staticmethod
    def hero(eyebrow, title, text, links='', *args):
        return f'<h1>{escape(title)}</h1><p>{escape(text)}</p>{links}'

    @staticmethod
    def block(title, body):
        return f'<section><h2>{escape(title)}</h2>{body}</section>'

    @staticmethod
    def grid(cards):
        return ''.join(cards)

    @staticmethod
    def filter_attr(*args, **kwargs):
        return ''

    def card(self, title, text, link, *args, **kwargs):
        return self.anchor(link, title)

    def output(self, route, title, desc, body, **kwargs):
        self.pages[route] = body


def site_functions(api):
    """Use the actual changed renderers; unrelated navigation/build modules stay unloaded."""
    source = ROOT / 'scripts/build-score-site.py'
    names = {'work_pages', 'open_pages', 'file_section', 'voice_section', 'get_details',
             'get_open', 'open_metadata', 'open_download_label', 'fact_list', 'full_score_label'}
    parsed = ast.parse(source.read_text(encoding='utf-8'), filename=str(source))
    nodes = [node for node in parsed.body if isinstance(node, ast.FunctionDef) and node.name in names]
    nodes.extend(node for node in parsed.body if isinstance(node, ast.Assign) and
                 any(isinstance(target, ast.Name) and target.id == 'LIBRARY_SECTION_EXCLUSIONS'
                     for target in node.targets))
    selected = ast.Module(body=nodes, type_ignores=[])
    module = types.ModuleType('_score_rights_render_test')
    module.__dict__.update(escape=escape, urlparse=urlparse, sys=sys, score_publication=publication,
                          score_community=types.SimpleNamespace(access_notice=lambda *args: ''),
                          licensed_arrangements=licensed_arrangements, BASE='https://taitai2025.github.io',
                          part_section_aliases=part_section_aliases,
                          filtered=lambda *args, **kwargs: '', open_card=lambda *args: '')
    for name in ('anchor', 'hero', 'output', 'grid', 'fact_list'):
        setattr(module, name, getattr(api, name))
    sys.modules[module.__name__] = module
    exec(compile(selected, str(source), 'exec'), module.__dict__)
    return module


class RightsDisplayTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.works = json.loads((ROOT / 'scores/data/works.json').read_text(encoding='utf-8'))
        cls.data, cls.by_work = publication.read(cls.works)
        cls.opens = json.loads((ROOT / 'scores/data/sources.json').read_text(encoding='utf-8'))['openScores']

    def test_score_facts_distinguish_movements_and_editorial_rehearsal_sections(self):
        cases = {'sichou-zhilu': '全曲与排练分段', 'wode-zuguo': '全曲与排练分段', 'taiyang-song': '乐章'}
        for slug, label in cases.items():
            with self.subTest(work=slug):
                page = (ROOT / 'scores/work' / slug / 'index.html').read_text(encoding='utf-8')
                self.assertIn('<dt>' + label + '</dt>', page)
                if label != '乐章':
                    self.assertNotIn('<dt>乐章</dt>', page)

    def test_unknown_does_not_invent_publication_or_reuse_permission(self):
        page = publication.work_evidence(PageApi(), [])
        self.assertIn('出版情况', page)
        self.assertIn('怎样查阅与使用', page)
        self.assertIn('原谱的出版版次还在核对', page)
        self.assertIn('用于商业用途前，请向对应谱本的权利人确认', page)

    def test_published_record_is_not_a_reuse_license(self):
        rows = [row for row in self.data['evidence'] if row['kind'] == 'published']
        self.assertTrue(rows)
        for row in rows:
            page = publication.work_evidence(PageApi(), [row])
            self.assertIn('已查到原谱的出版记录', page)
            self.assertIn('用于商业用途前，请向对应谱本的权利人确认', page)
            self.assertIn('转载请查该版许可', page)
            self.assertIn(escape(row['edition']), page)
            self.assertIn(escape(row['terms']), page)

    def test_performance_evidence_is_not_publication(self):
        row = {'kind': 'programme'}
        self.assertEqual(publication.publication_status([row]), '已查到演出资料。原谱的出版信息还在核对。')
        self.assertNotIn('已查到原谱的出版记录', publication.publication_status([row]))

    def test_partial_movement_and_public_score_stay_edition_specific(self):
        row = {'kind': 'publicScore', 'additionalKinds': ['published']}
        self.assertIn('具体版次和对应乐章', publication.publication_status([row]))
        self.assertIn('正式出版信息还在核对', publication.publication_status([{'kind': 'publicScore'}]))

    def test_harmony_of_colors_lists_schott_hire_and_keeps_the_other_programme_order(self):
        rows = self.by_work['qicai-zhihe']
        rental, = [row for row in rows if row['kind'] == 'rental']
        self.assertEqual(publication.labels(rental), ('出版机构提供租谱', '已出版'))
        self.assertIn('2022', rental['edition'])
        self.assertIn('LS 6228-1', rental['edition'])
        self.assertEqual(rental['url'], 'https://www.schott-music.com/en/harmony-of-colors-no558808.html')
        programme, = [row for row in rows if row['kind'] == 'programme']
        self.assertIn('2015', programme['edition'])
        self.assertIn('第二乐章', programme['edition'])
        self.assertIn('向对应谱本的权利人确认', publication.work_access_status(rows))

    def test_hkco_activity_scope_is_not_a_blanket_open_license(self):
        row = {'url': 'https://www.hkco.org/sc/Others/Test.html', 'terms': '只供香港国际青年中乐节活动使用'}
        self.assertIn('活动限定谱', publication.work_access_status([row]))
        row['terms'] = '使用范围待核'
        self.assertNotIn('活动限定谱', publication.work_access_status([row]))

    def test_cc_noncommercial_is_not_commercial_permission(self):
        record = {'license': 'https://creativecommons.org/licenses/by-nc/4.0/'}
        text = publication.free_access_status(record)
        self.assertIn('非商业转载与改编', text)
        self.assertIn('商业使用与售卖需另获授权', text)
        self.assertNotIn('包括商业用途', text)

    def test_cc_by_and_sharealike_keep_different_conditions(self):
        by = publication.free_access_status({'license': 'CC BY 3.0', 'licenseUrl': 'https://creativecommons.org/licenses/by/3.0/'})
        sa = publication.free_access_status({'license': 'CC BY-SA 3.0', 'licenseUrl': 'https://creativecommons.org/licenses/by-sa/3.0/'})
        self.assertIn('包括商业用途', by)
        self.assertNotIn('相同许可', by)
        self.assertIn('相同许可', sa)

    def test_free_text_or_mismatched_license_cannot_grant_rights(self):
        for record in [
            {'license': '免费下载'},
            {'license': 'CC BY-NC 4.0'},
            {'license': 'CC BY-NC 4.0', 'licenseUrl': 'https://creativecommons.org/licenses/by/3.0/'},
            {'license': 'CC BY 3.0', 'licenseUrl': 'https://creativecommons.org.evil.invalid/licenses/by/3.0/'},
        ]:
            with self.subTest(record=record):
                self.assertIn('确认', publication.free_access_status(record))
                self.assertNotIn('包括商业用途', publication.free_access_status(record))

    def test_public_domain_is_attributed_and_version_limited(self):
        text = publication.free_access_status({'license': '公版（IMSLP 版本标注）'})
        self.assertIn('原站将这一版标为公版', text)
        self.assertIn('适用地区', text)
        self.assertIn('现代改编版请查看对应的许可', text)

    def test_existing_evidence_and_links_remain_escaped_and_complete(self):
        for rows in self.by_work.values():
            page = publication.work_evidence(PageApi(), rows)
            links = Links(page).values
            for row in rows:
                self.assertIn(row['url'], links)
                if row.get('sourceUrl'):
                    self.assertIn(row['sourceUrl'], links)
                self.assertIn(escape(row['terms']), page)
        row = {'kind': 'publicScore', 'url': 'https://example.org/score', 'source': '<source>',
               'edition': '<script>alert(1)</script>', 'terms': '<img src=x onerror=alert(1)>'}
        page = publication.work_evidence(PageApi(), [row])
        self.assertNotIn('<script>', page)
        self.assertNotIn('<img', page)
        self.assertIn('&lt;script&gt;', page)

    def test_every_library_page_has_status_and_keeps_its_downloads(self):
        api = PageApi()
        site = site_functions(api)
        works = copy.deepcopy(self.works)
        for work in works:
            work.setdefault('variants', [])
        site.work_pages(works, {}, self.by_work)
        self.assertEqual(len(api.pages), len(works))
        for work in works:
            page = api.pages['/scores/work/' + work['slug'] + '/']
            self.assertIn('出版情况', page)
            self.assertIn('怎样查阅与使用', page)
            for key in ('combined', 'parts', 'fullScores'):
                for file in work[key]:
                    self.assertIn(file['url'], Links(page).values)

    def test_every_open_page_has_status_and_keeps_source_and_downloads(self):
        api = PageApi()
        site_functions(api).open_pages(self.opens)
        for work in self.opens:
            page = api.pages['/scores/open/' + work['slug'] + '/']
            self.assertIn('出版情况', page)
            self.assertIn('怎样查阅与使用', page)
            links = Links(page).values
            self.assertIn(work['source'], links)
            for volume in work.get('volumes', []):
                self.assertIn(volume['download'], links)
            if not work.get('volumes') and work['download'] != work['source']:
                self.assertIn(work['download'], links)
            if work.get('licenseUrl'):
                self.assertIn(work['licenseUrl'], links)

    def test_all_licensed_pages_show_nc_and_keep_files(self):
        api = PageApi()
        # This is page rendering QA. Existing binary/hash validation is unchanged.
        with patch.object(licensed_arrangements, 'verified_file', return_value=None):
            licensed_arrangements.build(api)
        for route in (licensed_arrangements.WORK, licensed_arrangements.MARCH, licensed_arrangements.SUMMER):
            page = api.pages[route]
            self.assertIn('出版情况', page)
            self.assertIn('怎样查阅与使用', page)
            self.assertIn('商业使用与售卖需另获授权', page)
            self.assertIn('https://creativecommons.org/licenses/by-nc/4.0/', Links(page).values)
            slug = route.rstrip('/').split('/')[-1]
            self.assertIn(route + slug + '-jianpu.zip', Links(page).values)
            self.assertIn(route + slug + '-book.pdf', Links(page).values)


if __name__ == '__main__':
    unittest.main()
