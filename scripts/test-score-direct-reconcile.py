#!/usr/bin/env python3
"""Offline reconciliation, immutable URLs and trusted-workflow regression checks."""
from copy import deepcopy
from hashlib import sha1, sha256
import importlib.util
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

SPEC = importlib.util.spec_from_file_location('publisher', Path(__file__).with_name('pack-direct-parts.py'))
p = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(p)
TAG = 'minyue-jianpu-gb2025-example-20261210-v1'
OLD = 'minyue-jianpu-gb2025-example-20261209-v1'
DIGEST = 'a' * 64


def work(slug='example', tag=TAG):
    return {'slug': slug, 'title': 'Example', 'description': 'Original wording', 'partCount': 2,
            'parts': [{'url': f'{p.RELEASE}/{tag}/{slug}-parts-01.zip', 'bytes': 1000,
                       'count': 2, 'sha256': DIGEST, 'label': 'Download parts'}]}


def rows(item, expected):
    tag = item['parts'][0]['url'].rsplit('/', 2)[1]
    return {name: {'path': f'parts/{item["slug"]}/{tag}-{DIGEST[:16]}/{index:04}.pdf',
                   'pages': pages, 'bytes': 300, 'sha256': 'b' * 64}
            for index, (name, pages) in enumerate(expected.items(), 1)}


def sources(works):
    return {item['slug']: [(asset, asset['url'].rsplit('/', 2)[1] + '-' + DIGEST[:16], DIGEST)
                           for asset in item['parts']] for item in works}


def blob(data):
    return sha1(f'blob {len(data)}\0'.encode('ascii') + data).hexdigest()


class FakeBranch:
    """Use the real idempotency/index-publishing logic, with no Git or network."""
    indexed = p.AssetBranch.indexed
    publish_manifest = p.AssetBranch.publish_manifest

    def __init__(self, works, expected, with_receipts=True):
        self.manifest = {item['slug']: rows(item, expected[item['slug']]) for item in works}
        self.members = {r['path']: 'existing-pdf-object' for values in self.manifest.values() for r in values.values()}
        self.members.update({path: blob(data) for path, data in p.versioned_manifests(self.manifest).items()})
        self.members[p.MANIFEST] = 'existing-legacy-index'
        self.receipts = {item['slug']: p.publication_receipt(item, expected[item['slug']], self.manifest[item['slug']], self.members)
                         for item in works} if with_receipts else {}
        self.original_receipts = deepcopy(self.receipts)
        self.pending = 0
        self.added = []
        self.commits = []
        self.delivery = []

    def git(self, *args):
        assert args[:3] == ('hash-object', '-w', '--'), args
        return blob(Path(args[3]).read_bytes())

    def set_blob(self, path, oid):
        self.members[path] = oid

    def add(self, path, file):
        self.added.append(path)
        self.members.setdefault(path, 'new-verified-pdf-object')

    def commit(self, message):
        self.commits.append(message)
        self.pending = 0

    def verify_delivery(self, row):
        self.delivery.append(row)


class ReconcileTests(unittest.TestCase):
    def setUp(self):
        self.item = work()
        self.expected = {'example': {'高音笙.pdf': 4, '笛.pdf': 3}}

    def invoke(self, branch, works=None, extra=None, stage=None):
        items = works or [self.item]
        with patch.object(p, 'AssetBranch', return_value=branch), \
                patch.object(p, 'catalogue', return_value=(items, self.expected)), \
                patch.object(p, 'release_sources', side_effect=sources) as release, \
                patch.object(p, 'stage_work', side_effect=stage or AssertionError('No ZIP should be retrieved')) as staged, \
                patch.dict(os.environ, {'SCORE_ASSET_PUSH_TOKEN': 'synthetic-test-token'}), \
                patch('sys.argv', ['pack-direct-parts.py', *(extra if extra is not None else ['--reconcile'])]):
            p.main()
        return release, staged

    def test_editorial_changes_reuse_verified_metadata_without_release_or_zip(self):
        branch = FakeBranch([self.item], self.expected)
        self.item['title'] = 'New title'
        self.item['description'] = 'Edited text'
        self.item['parts'][0]['label'] = 'New download wording'
        release, staged = self.invoke(branch)
        release.assert_called_once_with([])
        staged.assert_not_called()
        self.assertEqual(branch.receipts, branch.original_receipts)
        self.assertFalse(branch.added)

    def test_missing_single_edition_index_backfills_without_retrieving_zip(self):
        branch = FakeBranch([self.item], self.expected)
        index = next(iter(p.versioned_manifests(branch.manifest)))
        expected_oid = branch.members.pop(index)
        release, staged = self.invoke(branch)
        release.assert_called_once_with([])
        staged.assert_not_called()
        self.assertEqual(branch.members[index], expected_oid)

    def test_first_scan_or_lost_receipt_rechecks_official_metadata_but_skips_current_pdfs(self):
        branch = FakeBranch([self.item], self.expected, with_receipts=False)
        release, staged = self.invoke(branch)
        release.assert_called_once_with([self.item])
        staged.assert_not_called()
        self.assertIn(p.RECEIPTS, branch.members)
        self.assertIn('example', branch.receipts)

    def test_changed_pages_or_archive_identity_invalidates_receipt(self):
        branch = FakeBranch([self.item], self.expected)
        for field, value in [('url', self.item['parts'][0]['url'].replace(TAG, OLD)),
                             ('bytes', 1001), ('count', 3), ('sha256', 'c' * 64)]:
            changed = deepcopy(self.item);changed['parts'][0][field] = value
            self.assertFalse(p.receipt_current(changed, self.expected['example'], branch.manifest['example'],
                                               branch.receipts['example'], branch.members), field)
        changed = {'高音笙.pdf': 5, '笛.pdf': 3}
        self.assertFalse(p.receipt_current(self.item, changed, branch.manifest['example'],
                                           branch.receipts['example'], branch.members))

    def test_missing_pdf_or_modified_legacy_rows_never_use_fast_path(self):
        branch = FakeBranch([self.item], self.expected)
        branch.members.pop(next(iter(branch.manifest['example'].values()))['path'])
        self.assertFalse(p.receipt_current(self.item, self.expected['example'], branch.manifest['example'],
                                           branch.receipts['example'], branch.members))
        branch = FakeBranch([self.item], self.expected)
        branch.manifest['example']['笛.pdf']['bytes'] += 1
        self.assertFalse(p.receipt_current(self.item, self.expected['example'], branch.manifest['example'],
                                           branch.receipts['example'], branch.members))

    def test_changed_pdf_git_object_invalidates_receipt_without_downloading_it(self):
        branch = FakeBranch([self.item], self.expected)
        branch.members[next(iter(branch.manifest['example'].values()))['path']] = 'unexpected-object'
        self.assertFalse(p.receipt_current(self.item, self.expected['example'], branch.manifest['example'],
                                           branch.receipts['example'], branch.members))

    def test_immutable_object_drift_is_not_reblessed_by_legacy_indexed_check(self):
        branch = FakeBranch([self.item], self.expected)
        original = deepcopy(branch.receipts)
        branch.members[next(iter(branch.manifest['example'].values()))['path']] = 'unexpected-object'
        self.assertTrue(branch.indexed('example', sources([self.item])['example'], self.expected['example']))
        with self.assertRaisesRegex(ValueError, 'Immutable PDF objects changed'):
            self.invoke(branch)
        self.assertEqual(branch.receipts, original)
        self.assertFalse(branch.added)

    def test_manual_run_does_not_rebless_known_pdf_object_drift(self):
        branch = FakeBranch([self.item], self.expected)
        original = deepcopy(branch.receipts)
        branch.members[next(iter(branch.manifest['example'].values()))['path']] = 'unexpected-object'
        with self.assertRaisesRegex(ValueError, 'Immutable PDF objects changed'):
            self.invoke(branch, extra=[])
        self.assertEqual(branch.receipts, original)

    def test_changed_legacy_index_rows_use_zip_validation_instead_of_reblessing(self):
        branch = FakeBranch([self.item], self.expected)
        correct = deepcopy(branch.manifest['example'])
        branch.manifest['example']['笛.pdf']['bytes'] += 1
        self.assertTrue(branch.indexed('example', sources([self.item])['example'], self.expected['example']))
        release, staged = self.invoke(branch, stage=lambda *args: correct)
        staged.assert_called_once()
        self.assertEqual(branch.manifest['example'], correct)

    def test_latest_full_catalogue_recovers_earlier_queued_publication(self):
        earlier = work('earlier')
        self.expected['earlier'] = {'二胡.pdf': 2}
        branch = FakeBranch([self.item], self.expected)
        release, staged = self.invoke(branch, works=[self.item, earlier],
                                     stage=lambda slug, assets, expected, scratch: rows(earlier, expected))
        release.assert_called_once_with([earlier])
        self.assertEqual(staged.call_args.args[0], 'earlier')
        self.assertIn('earlier', branch.receipts)
        self.assertEqual(len(branch.delivery), 1)

    def test_new_edition_retains_old_pdf_and_single_edition_urls(self):
        old = work(tag=OLD)
        branch = FakeBranch([old], self.expected)
        original_members = dict(branch.members)
        self.invoke(branch, stage=lambda slug, assets, expected, scratch: rows(self.item, expected))
        for name, oid in original_members.items():
            if name != p.MANIFEST:
                self.assertEqual(branch.members[name], oid, name)
        self.assertIn(f'{p.VERSIONED_INDEX}/example/{TAG}.json', branch.members)
        self.assertIn(f'{p.VERSIONED_INDEX}/example/{OLD}.json', branch.members)

    def test_existing_version_index_collision_fails_without_overwrite(self):
        branch = FakeBranch([self.item], self.expected)
        index = next(iter(p.versioned_manifests(branch.manifest)))
        branch.members[index] = 'different-object'
        with self.assertRaisesRegex(ValueError, 'Release index collision'):
            self.invoke(branch)
        self.assertEqual(branch.members[index], 'different-object')

    def test_failed_validation_does_not_record_a_receipt_and_retry_can_recover(self):
        branch = FakeBranch([], self.expected)
        with self.assertRaisesRegex(ValueError, 'synthetic encrypted validation failure'):
            self.invoke(branch, stage=ValueError('synthetic encrypted validation failure'))
        self.assertNotIn('example', branch.receipts)
        self.assertNotIn('example', branch.manifest)
        self.invoke(branch, stage=lambda slug, assets, expected, scratch: rows(self.item, expected))
        self.assertIn('example', branch.receipts)

    def test_delivery_failure_cannot_publish_a_new_receipt(self):
        branch = FakeBranch([], self.expected)
        with patch.object(branch, 'verify_delivery', side_effect=ValueError('synthetic delivery failure')):
            with self.assertRaisesRegex(ValueError, 'synthetic delivery failure'):
                self.invoke(branch, stage=lambda slug, assets, expected, scratch: rows(self.item, expected))
        self.assertNotIn(p.RECEIPTS, branch.members)
        self.assertNotIn('example', branch.original_receipts)
        self.assertNotIn('example', branch.manifest)

    def test_manual_verification_still_reads_official_metadata(self):
        branch = FakeBranch([self.item], self.expected)
        release, staged = self.invoke(branch, extra=[])
        release.assert_called_once_with([self.item])
        staged.assert_not_called()

    def test_reconcile_refuses_subset_and_output_modes(self):
        for option in [['--slugs', 'example'], ['--indexes-only'], ['--output', 'unused']]:
            with self.subTest(option=option), patch('sys.argv', ['pack-direct-parts.py', '--reconcile', *option]):
                with self.assertRaisesRegex(ValueError, 'full current catalogue'):
                    p.main()

    def test_existing_pdf_gate_still_requires_original_open_password_and_page_count(self):
        with p.fitz.open() as document:
            document.new_page().insert_text((72, 72), 'Synthetic test only; not a score')
            plain = document.tobytes()
            protected = document.tobytes(encryption=p.fitz.PDF_ENCRYPT_AES_256,
                                         owner_pw='SyntheticOwnerForTests', user_pw='SyntheticOpenForTests')
        with self.assertRaisesRegex(ValueError, 'open password'):
            p.approved_pdf(plain, 1)
        with self.assertRaisesRegex(ValueError, 'page count'):
            p.approved_pdf(protected, 2)
        before = sha256(protected).hexdigest()
        p.approved_pdf(protected, 1)
        self.assertEqual(sha256(protected).hexdigest(), before)
        with p.fitz.open(stream=protected, filetype='pdf') as document:
            self.assertTrue(document.needs_pass)
            self.assertFalse(document.authenticate('wrong-synthetic-password'))
            self.assertTrue(document.authenticate('SyntheticOpenForTests'))

    def test_workflow_only_runs_trusted_main_and_preserves_asset_writer_lock(self):
        text = (Path(__file__).resolve().parents[1] / '.github/workflows/pack-score-pdf-files.yml').read_text(encoding='utf-8')
        self.assertIn('branches: [main]', text)
        self.assertIn('ref: main', text)
        self.assertIn("github.ref == 'refs/heads/main'", text)
        self.assertIn("fromJSON('[\"push\",\"schedule\",\"workflow_dispatch\"]')", text)
        self.assertNotIn('pull_request:', text)
        self.assertNotIn('pull_request_target:', text)
        self.assertNotIn('workflow_run:', text)
        self.assertIn('group: pack-score-pdf-files', text)
        self.assertIn('cancel-in-progress: false', text)
        self.assertIn('persist-credentials: false', text)
        self.assertIn('python scripts/pack-direct-parts.py --reconcile', text)
        self.assertIn("cron: '37 */6 * * *'", text)
        self.assertNotIn('github.event.before', text)
        self.assertNotIn('git diff', text)
        self.assertIn('python scripts/pack-direct-parts.py --slugs "$SCORE_WORK_SLUGS"', text)


if __name__ == '__main__':
    unittest.main()
