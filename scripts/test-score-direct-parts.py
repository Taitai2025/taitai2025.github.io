#!/usr/bin/env python3
"""Exercise credential boundaries in the direct-part publisher without network."""
import importlib.util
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
