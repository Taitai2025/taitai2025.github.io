#!/usr/bin/env python3
"""Exercise credential boundaries in the direct-part publisher without network."""
import importlib.util
import json
from tempfile import TemporaryDirectory
import io
from email.message import Message
from pathlib import Path
import unittest
from unittest.mock import patch
from urllib.error import HTTPError
from urllib.request import BaseHandler, ProxyHandler, build_opener
from urllib.response import addinfourl


SPEC = importlib.util.spec_from_file_location(
    "pack_direct_parts", Path(__file__).with_name("pack-direct-parts.py"))
publisher = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(publisher)
FAKE_TOKEN = "fake-workflow-token-for-unit-tests"
TAG = "minyue-jianpu-gb2025-qiaoran-20261205-v1"
METADATA = f"{publisher.API}/releases/tags/{TAG}"


class VersionedIndexes(unittest.TestCase):
    def test_splits_editions_and_rejects_collisions_on_existing_versions(self):
        record = {"path": f"parts/qiaoran/{TAG}-0123456789abcdef/0001.pdf",
                  "bytes": 1024, "sha256": "a" * 64, "pages": 4}
        old_tag = "minyue-jianpu-20261130"
        older = {**record, "path": record["path"].replace(TAG, old_tag)}
        manifest = {"qiaoran": {"笙.pdf": record, "笛.pdf": older}}
        editions = publisher.versioned_manifests(manifest)
        current_path = f"{publisher.VERSIONED_INDEX}/qiaoran/{TAG}.json"
        old_path = f"{publisher.VERSIONED_INDEX}/qiaoran/{old_tag}.json"
        self.assertEqual(set(editions), {old_path, current_path})
        self.assertEqual(json.loads(editions[current_path]), {"qiaoran": {"笙.pdf": record}})
        self.assertEqual(json.loads(editions[old_path]), {"qiaoran": {"笛.pdf": older}})
        with TemporaryDirectory() as directory:
            destination = Path(directory)
            publisher.write_versioned_indexes(destination, manifest)
            publisher.write_versioned_indexes(destination, manifest)
            with self.assertRaisesRegex(ValueError, "Release index collision"):
                publisher.write_versioned_indexes(destination, {
                    "qiaoran": {"笙.pdf": {**record, "bytes": 2048}},
                })
            self.assertEqual((destination / current_path).read_bytes(), editions[current_path])
            self.assertEqual((destination / old_path).read_bytes(), editions[old_path])
        with self.assertRaisesRegex(ValueError, "Unrecognized published PDF path"):
            publisher.versioned_manifests({"another": {"笙.pdf": record}})

    def test_branch_backfills_even_if_the_legacy_index_did_not_change(self):
        with TemporaryDirectory() as directory:
            scratch = Path(directory)
            branch = object.__new__(publisher.AssetBranch)
            record = {"path": f"parts/qiaoran/{TAG}-0123456789abcdef/0001.pdf"}
            branch.manifest = {"qiaoran": {"笙.pdf": record}}
            branch.members = {publisher.MANIFEST: "original"}
            branch.pending = 0
            relative = f"{publisher.VERSIONED_INDEX}/qiaoran/{TAG}.json"
            with patch.object(branch, "git", return_value="index-oid") as git, \
                    patch.object(branch, "set_blob") as stage, patch.object(branch, "commit"):
                branch.publish_manifest(branch.manifest, scratch)
                stage.assert_called_once_with(relative, "index-oid")
                git.assert_called_once()
            branch.members[relative] = "index-oid"
            branch.pending = 0
            with patch.object(branch, "git", return_value="index-oid"), \
                    patch.object(branch, "set_blob") as stage, patch.object(branch, "commit"):
                branch.publish_manifest(branch.manifest, scratch)
                stage.assert_not_called()
                self.assertEqual(branch.pending, 0)


class MemoryHTTP(BaseHandler):
    """Return scripted responses through urllib's real redirect processing."""
    handler_order = 100

    def __init__(self, responses):
        self.responses = iter(responses)
        self.requests = []

    def https_open(self, request):
        self.requests.append(request)
        code, location = next(self.responses)
        headers = Message()
        headers["Content-Type"] = "application/json"
        if location:
            headers["Location"] = location
        response = addinfourl(io.BytesIO(b'{"ok": true}'), headers,
                              request.full_url, code)
        response.msg = "OK" if code == 200 else "Found"
        return response

    http_open = https_open


class FetchCredentialTests(unittest.TestCase):
    def capture_fetch(self, url, token=FAKE_TOKEN):
        env = {} if token is None else {"SCORE_ASSET_PUSH_TOKEN": token}
        with patch.dict(publisher.os.environ, env, clear=True), \
                patch.object(publisher, "urlopen", return_value=io.BytesIO(b"{}")) as opened:
            with publisher.fetch(url) as response:
                response.read()
        request = opened.call_args.args[0]
        self.assertEqual(opened.call_args.kwargs, {"timeout": 120})
        self.assertEqual(request.get_header("User-agent"), publisher.USER_AGENT)
        return request

    def test_canonical_metadata_uses_existing_workflow_identity(self):
        for tag in (TAG, "minyue-jianpu-20261105", "minyue-jianpu-20261105-twelve"):
            with self.subTest(tag=tag):
                request = self.capture_fetch(f"{publisher.API}/releases/tags/{tag}")
                self.assertEqual(request.get_header("Authorization"), f"Bearer {FAKE_TOKEN}")
                self.assertNotIn("Authorization", request.headers)
                self.assertEqual(request.unredirected_hdrs["Authorization"], f"Bearer {FAKE_TOKEN}")

    def test_without_workflow_identity_remains_anonymous(self):
        for token in (None, ""):
            with self.subTest(token_present=token is not None):
                self.assertIsNone(self.capture_fetch(METADATA, token).get_header("Authorization"))

    def test_downloads_and_noncanonical_targets_never_receive_identity(self):
        urls = [
            f"{publisher.RELEASE}/{TAG}/qiaoran-parts-01.zip",
            "https://release-assets.githubusercontent.com/example/file.zip",
            "https://raw.githubusercontent.com/Taitai2025/taitai2025.github.io/score-pdf-files/example.pdf",
            METADATA.replace("api.github.com", "api.github.com.example.org"),
            METADATA.replace("api.github.com", "api.github.com@example.org"),
            METADATA.replace("api.github.com", "user@api.github.com"),
            METADATA.replace("api.github.com", "api.github.com:443"),
            METADATA.replace("https://", "http://"),
            METADATA.replace("/Taitai2025/", "/another-owner/"),
            METADATA.replace("/taitai2025.github.io/", "/another-repository/"),
            METADATA.replace("/releases/tags/", "/releases/assets/"),
            METADATA + "?extra=1",
            METADATA + "#fragment",
            METADATA + "/../other",
            METADATA.replace("/releases/", "/%72eleases/"),
            publisher.API + "/releases/tags/unvalidated-tag",
        ]
        for url in urls:
            with self.subTest(url=url):
                self.assertIsNone(self.capture_fetch(url).get_header("Authorization"))

    def test_actual_redirect_processing_never_forwards_identity(self):
        targets = [
            "https://release-assets.githubusercontent.com/example/file.zip",
            "https://example.org/redirect-target",
            "http://example.org/redirect-target",
            METADATA,
        ]
        for code in (301, 302, 303, 307, 308):
            for target in targets:
                with self.subTest(code=code, target=target):
                    transport = MemoryHTTP([(code, target), (200, None)])
                    opener = build_opener(ProxyHandler({}), transport)
                    with patch.dict(publisher.os.environ, {"SCORE_ASSET_PUSH_TOKEN": FAKE_TOKEN}, clear=True), \
                            patch.object(publisher, "urlopen", side_effect=opener.open):
                        self.assertEqual(publisher.read_json(METADATA), {"ok": True})
                    self.assertEqual(len(transport.requests), 2)
                    self.assertEqual(transport.requests[0].get_header("Authorization"), f"Bearer {FAKE_TOKEN}")
                    self.assertIsNone(transport.requests[1].get_header("Authorization"))
                    self.assertEqual(transport.requests[1].full_url, target)

    def test_redirect_chain_does_not_reintroduce_identity(self):
        transport = MemoryHTTP([(302, "https://example.org/redirect-target"),
                                (307, METADATA), (200, None)])
        opener = build_opener(ProxyHandler({}), transport)
        with patch.dict(publisher.os.environ, {"SCORE_ASSET_PUSH_TOKEN": FAKE_TOKEN}, clear=True), \
                patch.object(publisher, "urlopen", side_effect=opener.open):
            self.assertEqual(publisher.read_json(METADATA), {"ok": True})
        self.assertEqual(len(transport.requests), 3)
        self.assertEqual(transport.requests[0].get_header("Authorization"), f"Bearer {FAKE_TOKEN}")
        self.assertTrue(all(r.get_header("Authorization") is None for r in transport.requests[1:]))

    def test_rate_limit_error_is_not_retried_or_bypassed(self):
        error = HTTPError(METADATA, 403, "rate limit exceeded", {}, None)
        with patch.dict(publisher.os.environ, {"SCORE_ASSET_PUSH_TOKEN": FAKE_TOKEN}, clear=True), \
                patch.object(publisher, "urlopen", side_effect=error) as opened:
            with self.assertRaises(HTTPError) as caught:
                publisher.read_json(METADATA)
        self.assertIs(caught.exception, error)
        self.assertEqual(opened.call_count, 1)


if __name__ == "__main__":
    unittest.main(verbosity=2)
