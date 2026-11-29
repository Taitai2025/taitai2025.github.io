"""Regression gates for concrete archive defects found in independent review."""
import copy
import json
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch
from urllib.parse import urlsplit

import orchestra_archive as archive

DATA = json.loads((archive.ROOT / 'scores/orchestras/ustc-nmou/archive.json').read_text(encoding='utf-8'))


class ArchiveValidation(unittest.TestCase):
    def rejected(self, change):
        data = copy.deepcopy(DATA)
        change(data)
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            source_urls = [source['url'] for source in DATA['sources']]
            photo_urls = [photo['src'] for photo in DATA['photos']]
            asset_paths = set()
            for url in source_urls + photo_urls:
                parsed = urlsplit(url)
                if parsed.hostname in {None, 'taitai2025.github.io'} and parsed.path.startswith('/assets/'):
                    asset_paths.add(parsed.path.lstrip('/'))
            for path in asset_paths:
                target_asset = root / path
                target_asset.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(archive.ROOT / path, target_asset)
            target = root / 'scores/orchestras/ustc-nmou'
            target.mkdir(parents=True)
            (target / 'archive.json').write_text(json.dumps(data, ensure_ascii=False), encoding='utf-8')
            with patch.object(archive, 'ROOT', root):
                with self.assertRaises(ValueError):
                    archive.load_archive('ustc-nmou')

    def test_rejects_impossible_event_date(self):
        self.rejected(lambda d: d['events'][0].update(date='2025-02-30', year=2025))

    def test_rejects_impossible_review_date(self):
        self.rejected(lambda d: d.update(updatedAt='2026-99-99'))

    def test_rejects_missing_source_document(self):
        self.rejected(lambda d: d['sources'][0].update(url='/assets/documents/honors/not-present.pdf#page=1'))

    def test_rejects_out_of_bounds_source_page(self):
        self.rejected(lambda d: d['sources'][0].update(url='/assets/documents/honors/nmou-annual-report-2025-2026.pdf#page=999'))

    def test_rejects_reverse_only_photo_link(self):
        def change(d):
            photo = d['photos'][0]
            event = next(e for e in d['events'] if e['id'] == photo['eventIds'][0])
            event['photoIds'].remove(photo['id'])
        self.rejected(change)

    def test_rejects_account_session_url(self):
        self.rejected(lambda d: d['sources'][0].update(url='https://mp.weixin.qq.com/cgi-bin/home?token=example'))


if __name__ == '__main__':
    unittest.main()
