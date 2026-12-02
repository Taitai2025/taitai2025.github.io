#!/usr/bin/env python3
"""Offline synthetic tests: no GitHub, real PDF, real key, or real password."""
import base64
import contextlib
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import re
import sys
import tempfile
import threading
import time
import unittest
import urllib.error
import urllib.request
from unittest.mock import patch

from cryptography.exceptions import InvalidTag
from cryptography.hazmat.primitives.ciphers.aead import AESGCM

SPEC = importlib.util.spec_from_file_location("jiumeng_vault_migrator", Path(__file__).with_name("migrate-jiumeng-vault.py"))
M = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = M
SPEC.loader.exec_module(M)

DEMO_PASSWORD = "public-synthetic-test-password-only"
RELEASES = [{"id": 1001 + i, "tag_name": f"{M.TAG_PREFIX}{i + 1:02d}"} for i in range(4)]


class Response(io.BytesIO):
    def __init__(self, data=b"", *, status=200, headers=None):
        super().__init__(data)
        self.status = status
        self.headers = headers if headers is not None else {"Content-Length": str(len(data))}


class FakeClock:
    def __init__(self, value=1000.0):
        self.value, self.waits = value, []

    def __call__(self):
        return self.value

    def wait(self, seconds, reason):
        self.waits.append((seconds, reason))
        self.value += seconds


def fixtures(payloads):
    result, ordinal = [], 0
    for i, data in enumerate(payloads):
        result.append(M.Source(f"BV{i:010d}", len(data), hashlib.sha256(data).hexdigest(), 8000 + i, f"synthetic-{i}.pdf", ordinal, i))
        ordinal += result[-1].chunk_count
    return result


class FakeGitHub:
    def __init__(self, sources, payloads):
        self.payloads = {source.asset_id: data for source, data in zip(sources, payloads)}
        self.stored = {release["id"]: {} for release in RELEASES}
        self.wrappers, self.upload_calls, self.download_calls = {}, [], []
        self.next_id = 1
        self.bad_receipt = False
        self.ambiguous_upload = False
        self.original_draft = True
        self.requests, self.retry_count = 0, 0
        self.upload_lock = threading.Lock()

    def release(self, release_id):
        if release_id == M.SOURCE_RELEASE_ID:
            return {"id": release_id, "tag_name": M.SOURCE_TAG, "draft": self.original_draft}
        return next(dict(row) for row in RELEASES if row["id"] == release_id)

    def assets(self, release_id):
        return json.loads(json.dumps(self.stored[release_id]))

    def source_response(self, source):
        self.download_calls.append(source.asset_id)
        if source.asset_id in self.payloads:
            return Response(self.payloads[source.asset_id])
        for assets in self.stored.values():
            for name, asset in assets.items():
                if asset["id"] == source.asset_id:
                    return Response(self.wrappers[name])
        raise AssertionError("unknown synthetic asset")

    def upload(self, release_id, name, payload):
        with self.upload_lock:
            return self._upload(release_id, name, payload)

    def _upload(self, release_id, name, payload):
        self.upload_calls.append((release_id, name, len(payload)))
        assert name not in self.stored[release_id], "a verified asset must never be overwritten"
        asset = {"id": self.next_id, "name": name, "size": len(payload), "state": "uploaded", "content_type": "application/javascript",
                 "digest": "sha256:" + hashlib.sha256(payload).hexdigest()}
        self.next_id += 1
        self.stored[release_id][name] = asset
        self.wrappers[name] = payload
        if self.ambiguous_upload:
            self.ambiguous_upload = False
            raise M.VaultError("github_transport_failure")
        return dict(asset, digest="sha256:" + "0" * 64) if self.bad_receipt else dict(asset)


def synthetic_html(sources):
    return '<button data-jm-lock>Lock</button>' + ''.join(
        f'<button data-jm-preview="{source.bv}">Preview</button><button data-jm-download="{source.bv}">Download</button>'
        for source in sources)


class VaultTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.root = Path(self.temporary.name)
        self.stop = threading.Event()
        self.output = io.StringIO()
        self.stdout = contextlib.redirect_stdout(self.output)
        self.stdout.__enter__()

    def tearDown(self):
        self.stdout.__exit__(None, None, None)
        self.temporary.cleanup()

    def setup_job(self, payloads=None):
        payloads = payloads or [b"%PDF-1.7\nsynthetic encrypted PDF bytes\n%%EOF\n"]
        sources = fixtures(payloads)
        client = FakeGitHub(sources, payloads)
        checkpoint = M.Checkpoint(self.root / "checkpoint.enc.json", DEMO_PASSWORD, sources, RELEASES, create=True)
        migrator = M.Migrator(client, checkpoint, sources, RELEASES, self.root / "tmp", self.root / "audit.json", self.stop)
        migrator.refresh_remote()
        return sources, client, checkpoint, migrator

    def test_protocol_envelope_roundtrip_wrong_password_tamper_and_aad_separation(self):
        value = {"format": M.FORMAT, "synthetic": "test-only", "files": {}}
        sealed = M.envelope(value, DEMO_PASSWORD, M.CATALOG_AAD)
        self.assertEqual(M.open_envelope(sealed, DEMO_PASSWORD, M.CATALOG_AAD)[0], value)
        for password, aad in [("incorrect-demo-password", M.CATALOG_AAD), (DEMO_PASSWORD, M.CHECKPOINT_AAD)]:
            with self.assertRaisesRegex(M.VaultError, "integrity_failure"):
                M.open_envelope(sealed, password, aad)
        cipher = bytearray(M.unb64u(sealed["data"])); cipher[0] ^= 1
        with self.assertRaises(M.VaultError):
            M.open_envelope(dict(sealed, data=M.b64u(cipher)), DEMO_PASSWORD, M.CATALOG_AAD)
        bad_kdf = dict(sealed["kdf"], iterations=1)
        with self.assertRaisesRegex(M.VaultError, "invalid_kdf"):
            M.open_envelope(dict(sealed, kdf=bad_kdf), DEMO_PASSWORD, M.CATALOG_AAD)

    def test_wrapper_exact_format_nonce_byte_order_and_aad(self):
        payload = b"%PDF-1.7\nfixture\n"
        source = fixtures([payload])[0]
        state = M.new_file_state(source, RELEASES)
        wrapper, cipher_bytes = M.seal_chunk(state, 0, payload)
        matched = re.fullmatch(rb'window\.__jiumengChunk\("([0-9a-f]{32})",0,"([A-Za-z0-9+/]+={0,2})"\);\n', wrapper)
        self.assertIsNotNone(matched)
        cipher = base64.b64decode(matched[2], validate=True)
        self.assertEqual(cipher_bytes, len(payload) + 16)
        self.assertEqual(M.chunk_iv(b"12345678", 256), b"12345678\x00\x00\x01\x00")
        aad = M.chunk_aad(state["fileId"], 0, len(payload), len(payload))
        self.assertEqual(aad, f"jiumeng-vault-v1|{state['fileId']}|0|{len(payload)}|{len(payload)}".encode())
        key, prefix = M.unb64u(state["key"], 32), M.unb64u(state["noncePrefix"], 8)
        self.assertEqual(AESGCM(key).decrypt(M.chunk_iv(prefix, 0), cipher, aad), payload)
        for changed in [aad + b"0", M.chunk_aad("a" * 32, 0, len(payload), len(payload)), M.chunk_aad(state["fileId"], 1, len(payload), len(payload))]:
            with self.assertRaises(InvalidTag):
                AESGCM(key).decrypt(M.chunk_iv(prefix, 0), cipher, changed)
        for index in [-1, 2 ** 32, True]:
            with self.assertRaises(M.VaultError):
                M.chunk_iv(prefix, index)

    def test_global_assignment_across_release_boundary_uses_fixed_ordinal(self):
        source = M.Source("BV0000000000", M.CHUNK_SIZE + 10, "a" * 64, 1, "fixture.pdf", 899, 0)
        state = M.new_file_state(source, RELEASES)
        self.assertEqual([row["releaseId"] for row in state["chunks"]], [RELEASES[0]["id"], RELEASES[1]["id"]])
        self.assertEqual([row["ordinal"] for row in state["chunks"]], [899, 900])
        self.assertEqual([row["cipherBytes"] for row in state["chunks"]], [M.CHUNK_SIZE + 16, 26])
        self.assertTrue(state["chunks"][1]["url"].endswith(state["fileId"] + "-00001.js"))

    def test_full_source_sha_checked_before_any_ciphertext_or_upload_and_temp_removed(self):
        sources, client, checkpoint, migrator = self.setup_job()
        original = client.payloads[sources[0].asset_id]
        client.payloads[sources[0].asset_id] = original[:-1] + bytes([original[-1] ^ 1])
        with self.assertRaisesRegex(M.VaultError, "source_digest_size"):
            migrator.migrate_file(sources[0])
        self.assertEqual(client.upload_calls, [])
        self.assertEqual(checkpoint.snapshot()["files"], {})
        self.assertEqual(list((self.root / "tmp").glob("*.part")), [])

    def test_source_length_header_mismatch_and_overlong_body_are_rejected(self):
        source = fixtures([b"%PDF-fixture"])[0]
        for response in [Response(b"%PDF-fixture", headers={"Content-Length": "999"}), Response(b"%PDF-fixtureBAD", headers={})]:
            class Client:
                def source_response(self, _): return response
            with self.assertRaises(M.VaultError):
                with M.verified_source(Client(), source, self.root / "tmp", self.stop):
                    self.fail("unverified bytes must not be exposed")
            self.assertEqual(list((self.root / "tmp").glob("*.part")), [])

    def test_small_offline_end_to_end_keeps_secrets_outside_checkpoints_and_reports(self):
        sources, client, checkpoint, migrator = self.setup_job()
        migrator.migrate(workers=1)
        self.assertTrue(migrator.verify_all())
        state = checkpoint.file(sources[0])
        self.assertTrue(all(row["verified"] for row in state["chunks"]))
        contents = checkpoint.path.read_text()
        audit = (self.root / "audit.json").read_text()
        logs = self.output.getvalue()
        for secret in [DEMO_PASSWORD, state["key"], state["noncePrefix"], state["fileId"], sources[0].bv]:
            self.assertNotIn(secret, contents)
            self.assertNotIn(secret, audit)
            self.assertNotIn(secret, logs)
        self.assertEqual(os.stat(checkpoint.path).st_mode & 0o777, 0o600)
        self.assertEqual(list((self.root / "tmp").glob("*.part")), [])
        self.assertEqual(len(client.upload_calls), 1)

    def test_two_chunk_pdf_roundtrips_exactly_and_preserves_original_digest(self):
        payload = b"%PDF-" + b"a" * (M.CHUNK_SIZE - 5) + b"second chunk\n%%EOF\n"
        sources, client, checkpoint, migrator = self.setup_job([payload])
        migrator.migrate(workers=1)
        self.assertTrue(migrator.verify_all())
        state = checkpoint.file(sources[0]); output = []
        key, prefix = M.unb64u(state["key"], 32), M.unb64u(state["noncePrefix"], 8)
        for index, row in enumerate(state["chunks"]):
            wrapper = client.wrappers[row["assetName"]]
            encoded = wrapper.split(b',"', 1)[1][:-4]
            cipher = base64.b64decode(encoded, validate=True)
            output.append(AESGCM(key).decrypt(M.chunk_iv(prefix, index), cipher, M.chunk_aad(state["fileId"], index, len(payload), row["cipherBytes"] - 16)))
        self.assertEqual(b"".join(output), payload)
        self.assertEqual(hashlib.sha256(b"".join(output)).hexdigest(), sources[0].sha256)

    def test_partial_run_cannot_emit_catalogue_even_with_valid_reader_html(self):
        sources, client, checkpoint, migrator = self.setup_job([b"%PDF-one", b"%PDF-two"])
        migrator.migrate(workers=1, limit=1)
        self.assertFalse(migrator.verify_all())
        reader = self.root / "reader.html"; reader.write_text(synthetic_html(sources))
        output = self.root / "catalog.enc.json"
        with self.assertRaisesRegex(M.VaultError, "all_verified_chunks"):
            migrator.write_catalogue(DEMO_PASSWORD, reader, output)
        self.assertFalse(output.exists())

    def test_catalogue_is_only_emitted_after_full_fresh_verification(self):
        sources, client, checkpoint, migrator = self.setup_job()
        migrator.migrate(workers=1)
        self.assertTrue(migrator.verify_all())
        reader = self.root / "reader.html"; reader.write_text(synthetic_html(sources))
        output = self.root / "catalog.enc.json"
        migrator.write_catalogue(DEMO_PASSWORD, reader, output)
        value, _, _ = M.open_envelope(json.loads(output.read_text()), DEMO_PASSWORD, M.CATALOG_AAD)
        self.assertEqual(value["html"], reader.read_text())
        self.assertEqual(value["count"], 1)
        self.assertEqual(value["totalBytes"], sources[0].bytes)
        descriptor = value["files"][sources[0].bv]
        self.assertEqual(set(descriptor), {"fileId", "key", "noncePrefix", "bytes", "sha256", "chunkSize", "chunks"})
        self.assertEqual(set(descriptor["chunks"][0]), {"index", "url", "cipherBytes"})
        self.assertNotIn(sources[0].bv, output.read_text())
        self.assertNotIn(descriptor["key"], output.read_text())

    def test_bad_upload_receipt_never_marks_chunk_verified(self):
        sources, client, checkpoint, migrator = self.setup_job(); client.bad_receipt = True
        with self.assertRaisesRegex(M.VaultError, "remote_wrapper"):
            migrator.migrate_file(sources[0])
        self.assertFalse(checkpoint.file(sources[0])["chunks"][0]["verified"])
        self.assertEqual(list((self.root / "tmp").glob("*.part")), [])

    def test_post_timeout_resolves_an_identical_asset_without_duplicate_upload(self):
        sources, client, checkpoint, migrator = self.setup_job(); client.ambiguous_upload = True
        migrator.migrate(workers=1)
        self.assertTrue(migrator.verify_all())
        self.assertEqual(len(client.upload_calls), 1)

    def test_resume_reuses_keys_and_exact_ciphertext_after_checkpoint_upload_gap(self):
        sources, client, checkpoint, migrator = self.setup_job()
        source = sources[0]
        state = checkpoint.ensure_file(source)
        wrapper, size = M.seal_chunk(state, 0, client.payloads[source.asset_id])
        chunk = checkpoint.prepared(source, 0, wrapper, size)
        client.upload(chunk["releaseId"], chunk["assetName"], wrapper)
        # Simulate exit after GitHub stored the asset but before receipt commit.
        resumed = M.Checkpoint(checkpoint.path, DEMO_PASSWORD, sources, RELEASES, create=False)
        runner = M.Migrator(client, resumed, sources, RELEASES, self.root / "tmp", self.root / "audit.json", self.stop)
        runner.refresh_remote(); runner.migrate(workers=1)
        self.assertTrue(runner.verify_all())
        self.assertEqual(resumed.file(source)["key"], state["key"])
        self.assertEqual(resumed.file(source)["noncePrefix"], state["noncePrefix"])
        self.assertEqual(len(client.upload_calls), 1)

    def test_completed_resume_does_not_download_or_upload_again(self):
        sources, client, checkpoint, migrator = self.setup_job()
        migrator.migrate(workers=1); self.assertTrue(migrator.verify_all())
        checkpoint2 = M.Checkpoint(checkpoint.path, DEMO_PASSWORD, sources, RELEASES, create=False)
        runner = M.Migrator(client, checkpoint2, sources, RELEASES, self.root / "tmp", self.root / "audit.json", self.stop)
        runner.refresh_remote(); runner.migrate(workers=1)
        self.assertEqual(len(client.download_calls), 1)
        self.assertEqual(len(client.upload_calls), 1)

    def test_checkpoint_wrong_password_changed_plan_or_ciphertext_is_rejected(self):
        sources, client, checkpoint, migrator = self.setup_job()
        with self.assertRaises(M.VaultError):
            M.Checkpoint(checkpoint.path, "different-public-demo-password", sources, RELEASES, create=False)
        altered = [M.dataclasses.replace(sources[0], sha256="0" * 64)]
        with self.assertRaisesRegex(M.VaultError, "plan_mismatch"):
            M.Checkpoint(checkpoint.path, DEMO_PASSWORD, altered, RELEASES, create=False)
        altered_release = [dict(row) for row in RELEASES]; altered_release[0]["id"] += 100
        with self.assertRaisesRegex(M.VaultError, "plan_mismatch"):
            M.Checkpoint(checkpoint.path, DEMO_PASSWORD, sources, altered_release, create=False)

    def test_fresh_verification_rejects_server_checksum_mismatch(self):
        sources, client, checkpoint, migrator = self.setup_job(); migrator.migrate(workers=1)
        chunk = checkpoint.file(sources[0])["chunks"][0]
        client.stored[chunk["releaseId"]][chunk["assetName"]]["digest"] = "sha256:" + "0" * 64
        with self.assertRaisesRegex(M.VaultError, "remote_wrapper"):
            migrator.verify_all()

    def test_deleted_asset_is_not_treated_as_complete(self):
        sources, client, checkpoint, migrator = self.setup_job(); migrator.migrate(workers=1)
        chunk = checkpoint.file(sources[0])["chunks"][0]
        client.stored[chunk["releaseId"]].pop(chunk["assetName"])
        self.assertFalse(migrator.verify_all())

    def test_original_release_must_remain_draft_and_targets_cannot_mix_foreign_assets(self):
        sources, client, checkpoint, migrator = self.setup_job()
        client.original_draft = False
        with self.assertRaisesRegex(M.VaultError, "must_stay_draft"):
            migrator.refresh_remote()
        client.original_draft = True
        client.stored[RELEASES[0]["id"]]["foreign.js"] = {"name": "foreign.js"}
        with self.assertRaisesRegex(M.VaultError, "unexpected_assets"):
            migrator.refresh_remote()

    def test_target_ids_and_tags_are_strict_and_cannot_republish_original_release(self):
        self.assertEqual(M.release_configuration(list(reversed(RELEASES))), RELEASES)
        for value in [RELEASES[:3], [dict(row, id=M.SOURCE_RELEASE_ID) if i == 0 else row for i, row in enumerate(RELEASES)],
                      [dict(row, tag_name="wrong") if i == 0 else row for i, row in enumerate(RELEASES)]]:
            with self.assertRaises(M.VaultError): M.release_configuration(value)

    def test_reader_markup_rejects_scripts_old_urls_event_handlers_and_missing_controls(self):
        sources = fixtures([b"%PDF-test"])
        good = synthetic_html(sources)
        M.validate_reader_html(good, sources)
        for bad in [good + '<script>alert(1)</script>', good + '<img src=x onerror="x()">', good + '<a href="javascript:alert(1)">x</a>',
                    good + '<a href="https://example.chatgpt.site">old</a>', good + '<a href="/internal/pdf/BV0000000000">old</a>',
                    good + '<iframe src="x"></iframe>', good.replace('data-jm-lock', 'data-other')]:
            with self.assertRaises(M.VaultError): M.validate_reader_html(bad, sources)

    def test_source_redirect_credentials_are_not_forwarded_and_external_host_is_rejected(self):
        source = fixtures([b"%PDF-test"])[0]
        calls = []
        client = M.GitHub("synthetic-public-token", self.stop)
        responses = [Response(status=302, headers={"Location": "https://release-assets.githubusercontent.com/test?signature=synthetic"}), Response(b"%PDF-test")]
        def request(url, **options):
            calls.append((url, options)); return responses.pop(0)
        client.request = request
        response = client.source_response(source); response.close()
        self.assertTrue(calls[0][1]["authenticated"])
        self.assertFalse(calls[1][1]["authenticated"])
        responses.append(Response(status=302, headers={"Location": "https://foreign.example/test"}))
        with self.assertRaisesRegex(M.VaultError, "unapproved_source_redirect"):
            client.source_response(source)

    def test_request_rejects_unapproved_destinations_before_any_network(self):
        class NoNetwork:
            def open(self, *_args, **_kwargs): raise AssertionError("network forbidden")
        client = M.GitHub("public-test-token", self.stop, opener=NoNetwork())
        for url, authenticated in [("https://foreign.example/", True), ("https://api.github.com.foreign.example/", True),
                                   ("http://api.github.com/", True), ("https://user:pass@api.github.com/", True),
                                   ("https://api.github.com:444/", True), ("https://api.github.com/", False)]:
            with self.assertRaises(M.VaultError): client.request(url, authenticated=authenticated)

    def test_retry_after_and_primary_reset_are_respected_without_bypass(self):
        self.assertEqual(M.retry_delay({"Retry-After": "90"}, clock=lambda: 10), 90)
        self.assertEqual(M.retry_delay({"X-RateLimit-Remaining": "0", "X-RateLimit-Reset": "100"}, clock=lambda: 10), 91)
        self.assertEqual(M.retry_delay({"Retry-After": "Thu, 01 Jan 1970 00:02:00 GMT"}, clock=lambda: 10), 110)
        self.assertEqual(M.retry_delay({"X-RateLimit-Remaining": "0"}, clock=lambda: 10), 60)
        self.assertEqual(M.retry_delay({"Retry-After": "5", "X-RateLimit-Remaining": "0", "X-RateLimit-Reset": "100"}, clock=lambda: 10), 91)
        for invalid in ["NaN", "Infinity", "-Infinity", "bad-header"]:
            self.assertEqual(M.retry_delay({"Retry-After": invalid}, default=120, clock=lambda: 10), 120)
            self.assertEqual(M.retry_delay({"X-RateLimit-Remaining": "0", "X-RateLimit-Reset": invalid}, default=120, clock=lambda: 10), 120)
        client = M.GitHub("public-test-token", self.stop, max_rate_wait=2)
        with self.assertRaisesRegex(M.VaultError, "rate_limit_wait"):
            client.wait(3, "test")

    def test_retry_after_on_503_is_honored_and_shared_quota_gates_next_request(self):
        class Opener:
            def __init__(self, responses): self.responses, self.calls = list(responses), []
            def open(self, request, **_options):
                self.calls.append(request)
                return self.responses.pop(0)
        opener = Opener([Response(b"temporary", status=503, headers={"Retry-After": "5"}), Response(b"{}")])
        client = M.GitHub("public-test-token", self.stop, opener=opener)
        waits = []
        def waited(seconds, reason):
            waits.append((seconds, reason)); client.not_before = 0
        client.wait = waited
        with client.request("https://api.github.com/test") as response:
            self.assertEqual(response.status, 200)
        self.assertTrue(any(seconds >= 5 for seconds, _ in waits))
        self.assertEqual(len(opener.calls), 2)
        future = str(int(M.time.time()) + 30)
        opener2 = Opener([Response(b"{}", headers={"X-RateLimit-Remaining": "0", "X-RateLimit-Reset": future}), Response(b"{}")])
        client2 = M.GitHub("public-test-token", self.stop, opener=opener2)
        waits2 = []
        def waited2(seconds, reason):
            waits2.append((seconds, reason)); client2.not_before = 0
        client2.wait = waited2
        client2.request("https://api.github.com/test").close()
        client2.request("https://uploads.github.com/test", method="POST", body=b"synthetic").close()
        self.assertTrue(any(seconds >= 29 and reason == "github_remaining_quota" for seconds, reason in waits2))

    def test_actual_http_request_never_attaches_auth_to_release_cdn(self):
        class Opener:
            def __init__(self): self.requests = []
            def open(self, request, **_options):
                self.requests.append(request); return Response(b"synthetic")
        opener = Opener()
        client = M.GitHub("public-test-token", self.stop, opener=opener)
        client.request("https://api.github.com/test").close()
        client.request("https://release-assets.githubusercontent.com/test", authenticated=False).close()
        self.assertEqual(opener.requests[0].get_header("Authorization"), "Bearer public-test-token")
        self.assertIsNone(opener.requests[1].get_header("Authorization"))

    def test_exclusive_checkpoint_prevents_concurrent_writers(self):
        path = self.root / "locked.enc.json"
        with M.exclusive_checkpoint(path):
            with self.assertRaisesRegex(M.VaultError, "already_in_use"):
                with M.exclusive_checkpoint(path): self.fail("second writer must be blocked")

    def test_four_workers_keep_independent_keys_atomic_checkpoint_and_monotonic_report(self):
        payloads = [b"%PDF-1.7\nsynthetic " + bytes([65 + i]) * (10000 + i) for i in range(8)]
        sources, client, checkpoint, migrator = self.setup_job(payloads)
        migrator.migrate(workers=4)
        self.assertTrue(migrator.verify_all())
        reloaded = M.Checkpoint(checkpoint.path, DEMO_PASSWORD, sources, RELEASES, create=False)
        states = list(reloaded.snapshot()["files"].values())
        self.assertEqual(len(states), 8)
        for name in ["key", "fileId", "noncePrefix"]:
            self.assertEqual(len({state[name] for state in states}), 8)
        self.assertEqual(json.loads((self.root / "audit.json").read_text())["chunksVerified"], 8)
        self.assertEqual(list((self.root / "tmp").glob("*.part")), [])

    def test_node_webcrypto_and_actual_browser_core_decrypt_python_fixture_without_secret_output(self):
        payload = b"%PDF-" + b"x" * (M.CHUNK_SIZE - 5) + b"second synthetic block\n%%EOF\n"
        sources, client, checkpoint, migrator = self.setup_job([payload])
        migrator.migrate(workers=1)
        self.assertTrue(migrator.verify_all())
        result = M.check_interoperability(migrator, DEMO_PASSWORD)
        self.assertEqual(result, {"ok": True, "files": 1, "chunks": 2, "core": "Node WebCrypto"})
        core = Path(__file__).resolve().parents[1] / "scores/library/jiumeng/vault/vault-crypto.mjs"
        self.assertTrue(core.is_file(), "the real browser core is required for the integration gate")
        result = M.check_interoperability(migrator, DEMO_PASSWORD, core_module=core)
        self.assertEqual(result, {"ok": True, "files": 1, "chunks": 2, "core": "vault-crypto.mjs"})
        state = checkpoint.file(sources[0])
        for secret in [DEMO_PASSWORD, state["key"], state["noncePrefix"]]:
            self.assertNotIn(secret, self.output.getvalue())

    def test_password_length_matches_browser_utf16_limit(self):
        salt = bytes(16)
        self.assertEqual(len(M.derive_key("p" * 256, salt)), 32)
        for password in ["p" * 257, "\U0001f3b5" * 129, "\ud800"]:
            with self.assertRaisesRegex(M.VaultError, "invalid_password"):
                M.derive_key(password, salt)

    def test_httpx_bounded_segmented_reads_headers_eof_and_close(self):
        import httpx
        class Raw:
            status_code = 206
            headers = httpx.Headers({"Content-Type": "application/octet-stream", "Content-Length": "10"})
            def __init__(self): self.closed = False; self.reads = 0
            def iter_raw(self, chunk_size):
                self.chunk_size = chunk_size
                for chunk in [b"abc", b"", b"defgh", b"ij"]:
                    self.reads += 1
                    yield chunk
            def close(self): self.closed = True
        raw = Raw(); response = M.HttpxResponse(raw, (httpx.TransportError,))
        self.assertEqual(response.status, 206)
        self.assertEqual(response.headers.get("content-type"), "application/octet-stream")
        self.assertEqual(response.read(0), b"")
        self.assertEqual(raw.reads, 0)
        self.assertEqual(response.read(1), b"a")
        self.assertEqual(response.read(4), b"bcde")
        self.assertEqual(response.read(100), b"fghij")
        self.assertEqual(response.read(1), b"")
        self.assertEqual(raw.chunk_size, 64 * 1024)
        response.close(); response.close()
        self.assertTrue(raw.closed)
        with self.assertRaises(ValueError): response.read(1)

    def test_httpx_partial_stream_failure_closes_and_exposes_no_exception_detail(self):
        import httpx
        class Raw:
            status_code = 200
            headers = httpx.Headers()
            def __init__(self): self.closed = False
            def iter_raw(self, chunk_size):
                yield b"prefix"
                raise httpx.ReadError("synthetic private transport detail")
            def close(self): self.closed = True
        raw = Raw(); response = M.HttpxResponse(raw, (httpx.TransportError,))
        self.assertEqual(response.read(2), b"pr")
        with self.assertRaises(urllib.error.URLError) as caught: response.read(100)
        self.assertNotIn("private transport detail", str(caught.exception))
        self.assertTrue(raw.closed)

    def test_httpx_pools_are_per_thread_and_use_explicit_same_proxy_ca_without_redirects(self):
        import httpx
        configurations, clients = [], []
        factory_lock = threading.Lock()
        def factory(**options):
            client = httpx.Client(**options, transport=httpx.MockTransport(lambda request: httpx.Response(200, content=b"{}")))
            with factory_lock:
                configurations.append(options); clients.append(client)
            return client
        opener = M.HttpxOpener(client_factory=factory, proxy_resolver=lambda url: None)
        first = opener.client_for("https://api.github.com/test")
        self.assertIs(first, opener.client_for("https://uploads.github.com/test"))
        barrier = threading.Barrier(3); obtained = []
        def worker():
            client = opener.client_for("https://api.github.com/test")
            obtained.append(client); barrier.wait(); barrier.wait()
        threads = [threading.Thread(target=worker) for _ in range(2)]
        for thread in threads: thread.start()
        barrier.wait()
        self.assertEqual(len({id(first), *(id(client) for client in obtained)}), 3)
        barrier.wait()
        for thread in threads: thread.join()
        for config in configurations:
            self.assertFalse(config["trust_env"])
            self.assertFalse(config["follow_redirects"])
            self.assertIs(config["verify"], opener.ssl_context)
            self.assertIsNone(config["proxy"])
        opener.close()
        self.assertTrue(all(client.is_closed for client in clients))

    def test_httpx_no_redirect_following_cookie_reuse_or_auth_forwarding(self):
        import httpx
        seen = []
        class Stream(httpx.SyncByteStream):
            def __iter__(self): yield b"synthetic source"
        def handler(request):
            seen.append(request)
            if request.url.host == "api.github.com":
                return httpx.Response(302, headers={"Location": "https://release-assets.githubusercontent.com/fixture", "Set-Cookie": "private_cookie=test; Domain=.github.com; Path=/"}, stream=Stream())
            return httpx.Response(200, stream=Stream())
        factory = lambda **options: httpx.Client(**options, transport=httpx.MockTransport(handler))
        opener = M.HttpxOpener(client_factory=factory, proxy_resolver=lambda url: None)
        client = M.GitHub("public-test-token", self.stop, opener=opener, transport="httpx")
        try:
            source = fixtures([b"%PDF-fixture"])[0]
            with client.source_response(source) as response:
                self.assertEqual(response.read(), b"synthetic source")
            self.assertEqual(len(seen), 2)
            self.assertEqual(seen[0].headers.get("authorization"), "Bearer public-test-token")
            self.assertIsNone(seen[1].headers.get("authorization"))
            self.assertTrue(all(request.headers.get("cookie") is None for request in seen))
            self.assertEqual(len(opener.client_for("https://api.github.com/test").cookies), 0)
        finally: client.close()

    def test_httpx_connection_retry_reuses_exact_post_body_and_counts_every_attempt(self):
        import httpx
        requests = []
        class Stream(httpx.SyncByteStream):
            def __iter__(self): yield b"{}"
        def handler(request):
            requests.append(request)
            if len(requests) == 1: raise httpx.ConnectError("synthetic connect failure")
            return httpx.Response(201, stream=Stream())
        factory = lambda **options: httpx.Client(**options, transport=httpx.MockTransport(handler))
        opener = M.HttpxOpener(client_factory=factory, proxy_resolver=lambda url: None)
        clock = FakeClock()
        client = M.GitHub("public-test-token", self.stop, opener=opener, transport="httpx", clock=clock, monotonic=clock)
        waits = clock.waits; client.wait = clock.wait
        try:
            result = client.upload(1001, "a" * 32 + "-00000.js", b"immutable synthetic ciphertext")
            self.assertEqual(result, {})
            self.assertEqual([request.content for request in requests], [b"immutable synthetic ciphertext"] * 2)
            self.assertEqual(client.retry_count, 1)
            self.assertEqual(len(client.upload_pacer.history), 2)
            self.assertTrue(any(reason == "transport_retry" for _, reason in waits))
        finally: client.close()

    def test_upload_pacer_is_one_strict_rolling_budget_and_can_cancel(self):
        clock = [1000.0]; waits, admitted = [], []
        pacer = M.UploadPacer(clock=lambda: clock[0], on_admit=lambda history: admitted.append(history), min_interval=0)
        def wait(seconds, reason):
            waits.append((seconds, reason)); clock[0] += seconds
        for _ in range(60): pacer.acquire(self.stop, wait)
        self.assertEqual(waits, [])
        pacer.acquire(self.stop, wait)
        self.assertEqual(len(waits), 1)
        self.assertGreaterEqual(waits[0][0], 60)
        self.assertEqual(waits[0][1], "upload_minute_budget")
        self.assertTrue(all(len(history) <= 60 for history in admitted))
        stopped = threading.Event(); stopped.set()
        with self.assertRaisesRegex(M.VaultError, "interrupted"): pacer.acquire(stopped, wait)

    def test_upload_budget_is_encrypted_and_resume_does_not_reset_it(self):
        sources, fake, checkpoint, migrator = self.setup_job()
        client = M.GitHub("public-test-token", self.stop)
        client.bind_upload_checkpoint(checkpoint)
        client.upload_pacer.acquire(self.stop, lambda *_: self.fail("fresh budget should not wait"))
        saved = checkpoint.snapshot()["uploadAttemptTimes"]
        self.assertEqual(len(saved), 1)
        reloaded = M.Checkpoint(checkpoint.path, DEMO_PASSWORD, sources, RELEASES, create=False)
        client2 = M.GitHub("public-test-token", self.stop)
        client2.bind_upload_checkpoint(reloaded)
        self.assertEqual(list(client2.upload_pacer.history), saved)
        self.assertNotIn("uploadAttemptTimes", checkpoint.path.read_text())
        # A legacy recent checkpoint with file work is conservative until its
        # prior minute expires, including attempts without a saved receipt.
        checkpoint.ensure_file(sources[0])
        with checkpoint.lock:
            checkpoint.data.pop("uploadAttemptTimes"); checkpoint.save()
        client3 = M.GitHub("public-test-token", self.stop)
        client3.bind_upload_checkpoint(checkpoint)
        self.assertEqual(len(client3.upload_pacer.history), 60)

    def test_terminal_403_429_persist_retry_after_without_reconcile_get(self):
        sources, fake, checkpoint, migrator = self.setup_job()
        source = sources[0]
        state = checkpoint.ensure_file(source)
        wrapper, size = M.seal_chunk(state, 0, fake.payloads[source.asset_id])
        chunk = checkpoint.prepared(source, 0, wrapper, size)
        with checkpoint.lock:
            checkpoint.data["uploadAttemptTimes"] = []
            checkpoint.save()
        for status in [403, 429]:
            with self.subTest(status=status):
                clock, calls = FakeClock(2000 + status * 1000), []
                class Opener:
                    def open(self, request, **_options):
                        calls.append(request.get_method())
                        return Response(b"private error body", status=status,
                                        headers={"Retry-After": "120", "X-RateLimit-Resource": "core"})
                client = M.GitHub("private-synthetic-token", self.stop, opener=Opener(), retries=0, clock=clock, monotonic=clock)
                client.wait = clock.wait
                client.bind_upload_checkpoint(checkpoint)
                migrator.client = client
                before = clock()
                with self.assertRaises(M.HttpFailure) as caught:
                    migrator.upload_chunk(chunk, wrapper)
                self.assertEqual(caught.exception.status, status)
                self.assertEqual(calls, ["POST"])
                self.assertEqual(client.retry_count, 0)
                self.assertEqual(client.not_before, before + 120)
                reloaded = M.Checkpoint(checkpoint.path, DEMO_PASSWORD, sources, RELEASES, create=False)
                self.assertEqual(reloaded.snapshot()["githubNotBefore"], before + 120)
                self.assertNotIn("githubNotBefore", checkpoint.path.read_text())
                self.assertTrue(client.upload_lock.acquire(blocking=False))
                client.upload_lock.release()
        logs = [json.loads(row) for row in self.output.getvalue().splitlines()]
        diagnostics = [row for row in logs if row["event"] == "github_cooldown"]
        self.assertEqual([row["status"] for row in diagnostics], [403, 429])
        self.assertTrue(all(set(row) == {"event", "at", "status", "retryAttempt", "waitSeconds", "rateResource"} for row in diagnostics))
        for secret in ["private error body", "private-synthetic-token", chunk["assetName"], DEMO_PASSWORD]:
            self.assertNotIn(secret, self.output.getvalue())

    def test_last_retry_updates_longer_deadline_before_raising(self):
        sources, fake, checkpoint, migrator = self.setup_job()
        clock, calls = FakeClock(), []
        class Opener:
            def open(self, request, **_options):
                calls.append(request.get_method())
                return Response(b"rate limit", status=429, headers={"Retry-After": "2" if len(calls) == 1 else "120"})
        client = M.GitHub("public-test-token", self.stop, opener=Opener(), retries=1, clock=clock, monotonic=clock)
        client.wait = clock.wait; client.bind_upload_checkpoint(checkpoint)
        with self.assertRaises(M.HttpFailure):
            client.request("https://uploads.github.com/test", method="POST", body=b"synthetic")
        self.assertEqual(calls, ["POST", "POST"])
        self.assertEqual(client.retry_count, 1)
        self.assertEqual(checkpoint.snapshot()["githubNotBefore"], 1122)
        self.assertEqual(clock.waits, [(2, "github_rate_limit")])

    def test_rate_limit_header_survives_broken_error_body_and_resource_is_allowlisted(self):
        sources, fake, checkpoint, migrator = self.setup_job()
        clock = FakeClock()
        class Broken(Response):
            def read(self, *_):
                raise urllib.error.URLError("private error-body transport details")
        response = Broken(status=429, headers={"Retry-After": "180", "X-RateLimit-Resource": "https://private.invalid/secret"})
        class Opener:
            def open(self, *_args, **_options): return response
        client = M.GitHub("public-test-token", self.stop, opener=Opener(), retries=0, clock=clock, monotonic=clock)
        client.bind_upload_checkpoint(checkpoint)
        with self.assertRaises(M.HttpFailure) as caught:
            client.request("https://uploads.github.com/test?private=secret", method="POST", body=b"synthetic")
        self.assertEqual(caught.exception.status, 429)
        self.assertEqual(checkpoint.snapshot()["githubNotBefore"], 1180)
        self.assertTrue(response.closed)
        self.assertNotIn("rateResource", self.output.getvalue())
        self.assertNotIn("private", self.output.getvalue())
        self.assertNotIn("secret", self.output.getvalue())

    def test_excessive_advised_wait_is_persisted_and_does_not_reconcile(self):
        sources, fake, checkpoint, migrator = self.setup_job()
        source = sources[0]; state = checkpoint.ensure_file(source)
        wrapper, size = M.seal_chunk(state, 0, fake.payloads[source.asset_id])
        chunk = checkpoint.prepared(source, 0, wrapper, size)
        with checkpoint.lock:
            checkpoint.data["uploadAttemptTimes"] = []
            checkpoint.save()
        clock, calls = FakeClock(), []
        class Opener:
            def open(self, request, **_options):
                calls.append(request.get_method())
                return Response(status=429, headers={"Retry-After": "7200"})
        client = M.GitHub("public-test-token", self.stop, opener=Opener(), max_rate_wait=3600, clock=clock, monotonic=clock)
        client.bind_upload_checkpoint(checkpoint); migrator.client = client
        # No fake wait: the real wait rejects excessive advised waits before sleeping.
        with self.assertRaisesRegex(M.VaultError, "rate_limit_wait_exceeds"):
            migrator.upload_chunk(chunk, wrapper)
        self.assertEqual(calls, ["POST"])
        self.assertEqual(checkpoint.snapshot()["githubNotBefore"], 8200)

    def test_restored_cooldown_gates_first_get_and_cannot_be_shortened(self):
        sources, fake, checkpoint, migrator = self.setup_job()
        clock = FakeClock()
        first = M.GitHub("public-test-token", self.stop, clock=clock, monotonic=clock)
        first.bind_upload_checkpoint(checkpoint)
        first.defer_requests(180)
        first.defer_requests(20)
        self.assertEqual(checkpoint.snapshot()["githubNotBefore"], 1180)
        clock.value = 1050
        resumed = M.Checkpoint(checkpoint.path, DEMO_PASSWORD, sources, RELEASES, create=False)
        opened = []
        class Opener:
            def open(self, request, **_options):
                opened.append((clock(), request.get_method())); return Response(b"{}")
        client = M.GitHub("public-test-token", self.stop, opener=Opener(), clock=clock, monotonic=clock)
        client.wait = clock.wait; client.bind_upload_checkpoint(resumed)
        client.request("https://api.github.com/first-read-after-resume").close()
        self.assertEqual(opened, [(1180, "GET")])
        self.assertEqual(clock.waits, [(130, "github_remaining_quota")])
        self.assertEqual(resumed.snapshot()["githubNotBefore"], 1180)
        for invalid in [True, -1, float("inf"), float("nan"), "1180"]:
            with checkpoint.lock:
                checkpoint.data["githubNotBefore"] = invalid
            with self.assertRaisesRegex(M.VaultError, "invalid_checkpoint_cooldown"):
                M.GitHub("public-test-token", self.stop).bind_upload_checkpoint(checkpoint)

    def test_successful_exhausted_quota_is_durable_before_next_request(self):
        sources, fake, checkpoint, migrator = self.setup_job()
        clock = FakeClock()
        response = Response(b"{}", headers={"X-RateLimit-Remaining": "0", "X-RateLimit-Reset": "1120"})
        class Opener:
            def open(self, *_args, **_options): return response
        client = M.GitHub("public-test-token", self.stop, opener=Opener(), clock=clock, monotonic=clock)
        client.bind_upload_checkpoint(checkpoint)
        client.request("https://api.github.com/test").close()
        self.assertEqual(checkpoint.snapshot()["githubNotBefore"], 1121)

    def test_secondary_fallback_is_bounded_exponential_and_counts_retries(self):
        clock, calls = FakeClock(), []
        class Opener:
            def open(self, request, **_options):
                calls.append(clock())
                return Response(b"rate limit", status=403, headers={}) if len(calls) <= 8 else Response(b"{}")
        client = M.GitHub("public-test-token", self.stop, opener=Opener(), retries=8, clock=clock, monotonic=clock)
        client.wait = clock.wait
        client.request("https://api.github.com/test").close()
        self.assertEqual([seconds for seconds, reason in clock.waits], [60, 120, 240, 480, 960, 1920, 3600, 3600])
        self.assertTrue(all(reason == "github_rate_limit" for _, reason in clock.waits))
        self.assertEqual((client.requests, client.retry_count), (9, 8))

    def test_post_starts_are_serial_and_spaced_while_get_can_run(self):
        first_response_open = threading.Event()
        release_first = threading.Event()
        second_called = threading.Event()
        second_opened = threading.Event()
        guard, starts, errors = threading.Lock(), [], []
        active = [0, 0]
        class Tracked(Response):
            def close(self):
                if not self.closed:
                    with guard: active[0] -= 1
                super().close()
        class Opener:
            def open(self, request, **_options):
                if request.get_method() == "GET": return Response(b"get while upload response is held")
                with guard:
                    starts.append(time.monotonic())
                    active[0] += 1; active[1] = max(active)
                    if len(starts) == 2: second_opened.set()
                return Tracked(b"{}", status=201)
        client = M.GitHub("public-test-token", self.stop, opener=Opener())
        def upload(first):
            try:
                if not first: second_called.set()
                with client.request("https://uploads.github.com/test", method="POST", body=b"synthetic") as response:
                    if first:
                        first_response_open.set()
                        if not release_first.wait(3): raise AssertionError("test release missing")
                    response.read()
            except BaseException as error:
                errors.append(error)
        threads = [threading.Thread(target=upload, args=(first,)) for first in (True, False)]
        try:
            threads[0].start(); self.assertTrue(first_response_open.wait(2))
            threads[1].start(); self.assertTrue(second_called.wait(2))
            self.assertFalse(second_opened.wait(0.05))
            with client.request("https://api.github.com/parallel-read") as response:
                self.assertEqual(response.read(), b"get while upload response is held")
        finally:
            release_first.set()
            for thread in threads:
                if thread.ident is not None: thread.join(4)
        self.assertFalse(errors)
        self.assertFalse(any(thread.is_alive() for thread in threads))
        self.assertEqual(len(starts), 2)
        self.assertGreaterEqual(starts[1] - starts[0], 0.999)
        self.assertEqual(active, [0, 1])

    def test_actual_start_spacing_survives_variable_checkpoint_write_time(self):
        clock, starts = FakeClock(), []
        class Opener:
            def open(self, *_args, **_options):
                starts.append(clock()); return Response(b"{}", status=201)
        client = M.GitHub("public-test-token", self.stop, opener=Opener(), clock=clock, monotonic=clock)
        client.wait = clock.wait
        saves = []
        def persist(_history):
            saves.append(clock())
            if len(saves) == 1: clock.value += 2.0
        client.upload_pacer = M.UploadPacer(clock=clock, on_admit=persist)
        for _ in range(2): client.request("https://uploads.github.com/test", method="POST", body=b"synthetic").close()
        self.assertEqual(starts, [1002, 1003])
        self.assertEqual(clock.waits, [(1, "upload_spacing")])

    def test_upload_response_read_failure_and_queued_cancel_release_serial_slot(self):
        class Broken(Response):
            def read(self, *_): raise urllib.error.URLError("synthetic read failed")
        class Opener:
            def open(self, *_args, **_options): return Broken(b"{}", status=201)
        client = M.GitHub("public-test-token", self.stop, opener=Opener())
        response = client.request("https://uploads.github.com/test", method="POST", body=b"synthetic")
        with self.assertRaises(urllib.error.URLError): response.read()
        self.assertTrue(response.closed)
        self.assertTrue(client.upload_lock.acquire(blocking=False))
        errors = []
        def queued():
            try: client.request("https://uploads.github.com/test", method="POST", body=b"synthetic")
            except M.VaultError as error: errors.append(error.code)
        thread = threading.Thread(target=queued)
        try:
            thread.start(); self.stop.set(); thread.join(2)
        finally: client.upload_lock.release()
        self.assertFalse(thread.is_alive())
        self.assertEqual(errors, ["interrupted"])


if __name__ == "__main__":
    unittest.main()
