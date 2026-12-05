"""Exercise draft recovery without making any GitHub mutation or network call."""
import copy
from hashlib import sha256
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

SCRIPT = Path(__file__).with_name('publish-complete-score-transfer.py')
spec = importlib.util.spec_from_file_location('complete_publisher', SCRIPT)
publisher = importlib.util.module_from_spec(spec)
spec.loader.exec_module(publisher)


def response(args, value):
    return subprocess.CompletedProcess(args, 0, json.dumps(value), '')


class DraftAPI:
    """A draft is list-visible but deliberately unavailable by the REST tag URL."""
    def __init__(self, manifest, payloads):
        self.manifest = manifest
        self.payloads = payloads
        self.release = dict(id=470056913, tag_name=manifest['tag'], draft=True,
                            name=manifest['title'], body=manifest['body'], assets=[],
                            html_url='https://github.com/example/release')
        self.releases = [self.release]
        self.calls = []
        self.downloaded = dict(payloads)
        self.list_failure = False
        self.hide_created = False

    def __call__(self, *args, **kwargs):
        self.calls.append(args)
        if args[:2] == ('api', f'repos/{publisher.REPOSITORY}/releases?per_page=100'):
            if self.list_failure:
                raise ValueError('GitHub operation failed: api')
            assert args[2:] == ('--paginate', '--jq', '.[] | @json')
            rows = '\n'.join(json.dumps(release) for release in self.releases)
            return subprocess.CompletedProcess(args, 0, rows, '')
        if args[:2] == ('release', 'create'):
            assert not any(r['tag_name'] == self.manifest['tag'] for r in self.releases)
            assert '--draft' in args and '--latest=false' in args
            if not self.hide_created:
                self.releases = [self.release]
            return response(args, {})
        if args[:2] == ('release', 'upload'):
            name = Path(args[3]).name
            assert name not in {a['name'] for a in self.release['assets']}
            self.release['assets'].append({'name': name})
            return response(args, {})
        if args[:2] == ('release', 'download'):
            target = Path(args[args.index('--dir') + 1])
            for name, data in self.downloaded.items():
                (target / name).write_bytes(data)
            return response(args, {})
        if args[:2] == ('release', 'edit'):
            assert '--draft=false' in args and '--latest=false' in args
            self.release['draft'] = False
            return response(args, {})
        if args[:2] == ('api', f'repos/{publisher.REPOSITORY}/releases/tags/{self.manifest["tag"]}'):
            if self.release['draft']:
                raise AssertionError('A draft must not be queried through release-by-tag')
            return response(args, self.release)
        raise AssertionError(f'Unexpected GitHub invocation: {args!r}')

    def mutations(self):
        return [c for c in self.calls if c[:2] in
                (('release', 'create'), ('release', 'upload'), ('release', 'edit'))]


class CompleteReleasePublicationTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.root = Path(self.temp.name)
        self.payloads = {f'fixture{suffix}': f'Accepted bytes {i}'.encode()
                         for i, suffix in enumerate(('-combined.pdf', '-parts-01.zip',
                                                     '-staff-full-score.pdf', '-complete-protected.zip'))}
        self.manifest = dict(tag='minyue-jianpu-gb2025-fixture-20261205-v1',
                             title='Reviewed complete edition', body='Exact reviewed notes\n',
                             assets=[dict(name=name, bytes=len(data), sha256=sha256(data).hexdigest())
                                     for name, data in self.payloads.items()])
        self.paths = []
        for name, data in self.payloads.items():
            path = self.root / name
            path.write_bytes(data)
            self.paths.append(path)
        self.api = DraftAPI(self.manifest, self.payloads)
        self.environment = dict(GITHUB_REPOSITORY=publisher.REPOSITORY,
                                GITHUB_REF='refs/heads/main',
                                GITHUB_EVENT_NAME='workflow_dispatch', GITHUB_SHA='1' * 40)

    def tearDown(self):
        self.temp.cleanup()

    def publish(self, environment=None):
        with patch.object(publisher, 'gh', self.api), patch.dict(
                os.environ, self.environment if environment is None else environment, clear=True):
            return publisher.publish(self.manifest, self.paths)

    def assert_not_published(self):
        self.assertTrue(self.api.release['draft'])
        self.assertFalse(any(c[:2] == ('release', 'edit') for c in self.api.calls))

    def test_existing_draft_is_reused_and_all_four_assets_are_read_back(self):
        present = self.paths[0].name
        self.api.release['assets'] = [{'name': present}]
        self.assertEqual(self.publish(), self.api.release['html_url'])
        self.assertFalse(any(c[:2] == ('release', 'create') for c in self.api.calls))
        uploaded = [Path(c[3]).name for c in self.api.calls if c[:2] == ('release', 'upload')]
        self.assertEqual(set(uploaded), set(self.payloads) - {present})
        self.assertEqual(len(uploaded), 3)
        self.assertEqual(sum(c[:2] == ('release', 'download') for c in self.api.calls), 1)
        self.assertFalse(self.api.release['draft'])

    def test_new_release_is_created_only_after_empty_authenticated_discovery(self):
        self.api.releases = []
        self.publish()
        creates = [c for c in self.api.calls if c[:2] == ('release', 'create')]
        self.assertEqual(len(creates), 1)
        self.assertEqual(creates[0][creates[0].index('--target') + 1], '1' * 40)
        self.assertEqual(sum('?per_page=100' in c[1] for c in self.api.calls if c[0] == 'api'), 2)

    def test_lookup_matches_exact_tag_in_all_paginated_records(self):
        near = copy.deepcopy(self.api.release)
        near['tag_name'] += '-unrelated'
        self.api.releases = [near] * 100 + [self.api.release]
        with patch.object(publisher, 'gh', self.api):
            self.assertEqual(publisher.release_for_tag(self.manifest['tag'])['id'], 470056913)

    def test_duplicate_exact_tags_stop_before_any_mutation(self):
        duplicate = copy.deepcopy(self.api.release)
        duplicate['id'] += 1
        self.api.releases.append(duplicate)
        with self.assertRaisesRegex(ValueError, 'Multiple releases'):
            self.publish()
        self.assertEqual(self.api.mutations(), [])

    def test_published_release_cannot_be_modified_or_duplicated(self):
        self.api.release['draft'] = False
        with self.assertRaisesRegex(ValueError, 'already public'):
            self.publish()
        self.assertEqual(self.api.mutations(), [])

    def test_failed_discovery_does_not_create_a_release(self):
        self.api.list_failure = True
        with self.assertRaisesRegex(ValueError, 'GitHub operation failed'):
            self.publish()
        self.assertEqual(self.api.mutations(), [])

    def test_invisible_new_draft_stops_without_second_create_or_upload(self):
        self.api.releases = []
        self.api.hide_created = True
        with self.assertRaisesRegex(ValueError, 'newly created draft'):
            self.publish()
        self.assertEqual([c[:2] for c in self.api.mutations()], [('release', 'create')])
        self.assert_not_published()

    def test_existing_title_and_notes_must_match(self):
        for field in ('name', 'body'):
            with self.subTest(field=field):
                self.api = DraftAPI(self.manifest, self.payloads)
                self.api.release[field] = 'Unrelated edition'
                with self.assertRaisesRegex(ValueError, 'description differs'):
                    self.publish()
                self.assertEqual(self.api.mutations(), [])

    def test_unexpected_draft_asset_is_rejected_before_upload(self):
        self.api.release['assets'].append({'name': 'unreviewed.zip'})
        with self.assertRaisesRegex(ValueError, 'unexpected assets'):
            self.publish()
        self.assertEqual(self.api.mutations(), [])

    def test_same_size_changed_bytes_stop_before_publication(self):
        name = next(iter(self.payloads))
        self.api.downloaded[name] = b'X' * len(self.payloads[name])
        with self.assertRaisesRegex(ValueError, 'readback differs'):
            self.publish()
        self.assert_not_published()

    def test_truncated_asset_stops_before_publication(self):
        name = next(iter(self.payloads))
        self.api.downloaded[name] = self.payloads[name][:-1]
        with self.assertRaisesRegex(ValueError, 'readback differs'):
            self.publish()
        self.assert_not_published()

    def test_missing_or_extra_downloaded_asset_stops_before_publication(self):
        for extra in (False, True):
            with self.subTest(extra=extra):
                self.api = DraftAPI(self.manifest, self.payloads)
                if extra:
                    self.api.downloaded['extra.zip'] = b'extra'
                else:
                    self.api.downloaded.pop(next(iter(self.payloads)))
                with self.assertRaisesRegex(ValueError, 'asset list differs'):
                    self.publish()
                self.assert_not_published()

    def test_main_manual_dispatch_gates_run_before_any_github_call(self):
        for key, value in (('GITHUB_REPOSITORY', 'another/repo'),
                           ('GITHUB_REF', 'refs/heads/transfer-data'),
                           ('GITHUB_EVENT_NAME', 'push')):
            with self.subTest(key=key):
                self.api = DraftAPI(self.manifest, self.payloads)
                environment = dict(self.environment, **{key: value})
                with self.assertRaisesRegex(ValueError, 'manually dispatched main-branch'):
                    self.publish(environment)
                self.assertEqual(self.api.calls, [])


if __name__ == '__main__':
    unittest.main(verbosity=2)
