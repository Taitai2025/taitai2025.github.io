#!/usr/bin/env python3
"""Migrate the sealed Jiumeng PDFs to the public, outer-encrypted vault.

No releases are created or published by this program. The operator supplies four
existing release IDs and the module password in one JSON object on stdin:
    {"password": "...", "releases": [{"id": 123, "tag_name": "...-01"}, ...]}
Never put that JSON in an argument, a checked-in file, or a shell history entry.
Only encrypted checkpoints contain file keys. Reports/stdout contain counts.
"""

from __future__ import annotations

import argparse
import base64
import collections
import concurrent.futures
import contextlib
import dataclasses
import datetime as dt
import email.utils
import fcntl
import hashlib
import http.cookiejar
import html.parser
import io
import json
import math
import os
from pathlib import Path
import re
import secrets
import shutil
import signal
import ssl
import subprocess
import sys
import tempfile
import threading
import time
import urllib.error
import urllib.parse
import urllib.request

from cryptography.exceptions import InvalidTag
from cryptography.hazmat.primitives.ciphers.aead import AESGCM
from cryptography.hazmat.primitives.kdf.pbkdf2 import PBKDF2HMAC
from cryptography.hazmat.primitives import hashes


FORMAT = "jiumeng-vault-v1"
REPOSITORY = "Taitai2025/taitai2025.github.io"
SOURCE_RELEASE_ID = 465685083
SOURCE_TAG = "jiumeng-full-scores-20261202"
TAG_PREFIX = "jiumeng-vault-20261202-"
CHUNK_SIZE = 8 * 1024 * 1024
ASSETS_PER_RELEASE = 900
ITERATIONS = 600000
CATALOG_AAD = b"jiumeng-vault-v1:catalog"
CHECKPOINT_AAD = b"jiumeng-vault-v1:checkpoint"
EXPECTED_FILES = 719
EXPECTED_CHUNKS = 3419
EXPECTED_BYTES = 25590449454
MAX_SAFE_INTEGER = 2 ** 53 - 1
BV_RE = re.compile(r"BV[A-Za-z0-9]{10}\Z")
SHA_RE = re.compile(r"[a-f0-9]{64}\Z")
FILE_RE = re.compile(r"[a-f0-9]{32}\Z")
SOURCE_NAME_RE = re.compile(r"[A-Za-z0-9_-]+\.pdf\Z")
STDOUT_LOCK = threading.Lock()


class VaultError(Exception):
    """An intentionally non-secret error code suitable for a progress report."""

    def __init__(self, code: str):
        self.code = code
        super().__init__(code)


class HttpFailure(VaultError):
    def __init__(self, status: int):
        self.status = status
        super().__init__(f"github_http_{status}")


def now() -> str:
    return dt.datetime.now(dt.timezone.utc).isoformat()


def emit(event: str, **counts) -> None:
    with STDOUT_LOCK:
        print(json.dumps({"event": event, "at": now(), **counts}, separators=(",", ":")), flush=True)


def canonical(value) -> bytes:
    return json.dumps(value, ensure_ascii=False, separators=(",", ":"), sort_keys=True).encode("utf-8")


def b64u(value: bytes) -> str:
    return base64.urlsafe_b64encode(value).decode("ascii").rstrip("=")


def unb64u(value: str, expected: int | None = None) -> bytes:
    if not isinstance(value, str) or not value or not re.fullmatch(r"[A-Za-z0-9_-]+", value):
        raise VaultError("invalid_base64url")
    try:
        raw = base64.urlsafe_b64decode(value + "=" * (-len(value) % 4))
    except (ValueError, TypeError):
        raise VaultError("invalid_base64url") from None
    if b64u(raw) != value or (expected is not None and len(raw) != expected):
        raise VaultError("invalid_base64url_length")
    return raw


def derive_key(password: str, salt: bytes) -> bytes:
    if not isinstance(password, str) or not password:
        raise VaultError("invalid_password_input")
    try:
        encoded = password.encode("utf-8")
        utf16_units = len(password.encode("utf-16-le")) // 2
    except UnicodeError:
        raise VaultError("invalid_password_input") from None
    if len(encoded) > 1024 or utf16_units > 256:
        raise VaultError("invalid_password_input")
    if len(salt) != 16:
        raise VaultError("invalid_salt")
    return PBKDF2HMAC(algorithm=hashes.SHA256(), length=32, salt=salt, iterations=ITERATIONS).derive(encoded)


def envelope(value, password: str, aad: bytes, *, salt=None, key=None) -> dict:
    salt = salt if salt is not None else secrets.token_bytes(16)
    key = key if key is not None else derive_key(password, salt)
    nonce = secrets.token_bytes(12)
    data = AESGCM(key).encrypt(nonce, canonical(value), aad)
    return {"format": FORMAT, "kdf": {"name": "PBKDF2", "hash": "SHA-256", "iterations": ITERATIONS, "salt": b64u(salt)}, "nonce": b64u(nonce), "data": b64u(data)}


def open_envelope(value, password: str, aad: bytes) -> tuple[dict, bytes, bytes]:
    if not isinstance(value, dict) or set(value) != {"format", "kdf", "nonce", "data"} or value.get("format") != FORMAT:
        raise VaultError("invalid_envelope")
    kdf = value.get("kdf")
    if not isinstance(kdf, dict) or set(kdf) != {"name", "hash", "iterations", "salt"} or (kdf.get("name"), kdf.get("hash"), kdf.get("iterations")) != ("PBKDF2", "SHA-256", ITERATIONS):
        raise VaultError("invalid_kdf")
    salt, nonce, data = unb64u(kdf["salt"], 16), unb64u(value["nonce"], 12), unb64u(value["data"])
    if len(data) < 16 or len(data) > 32 * 1024 * 1024:
        raise VaultError("invalid_envelope_size")
    key = derive_key(password, salt)
    try:
        decoded = json.loads(AESGCM(key).decrypt(nonce, data, aad))
    except (InvalidTag, ValueError, UnicodeError):
        raise VaultError("checkpoint_password_or_integrity_failure") from None
    if not isinstance(decoded, dict):
        raise VaultError("invalid_envelope_plaintext")
    return decoded, salt, key


def atomic_json(path: Path, value, *, private=True) -> None:
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    descriptor, temporary = tempfile.mkstemp(prefix=path.name + ".", suffix=".tmp", dir=path.parent)
    try:
        os.fchmod(descriptor, 0o600 if private else 0o644)
        with os.fdopen(descriptor, "wb") as stream:
            stream.write(canonical(value) + b"\n")
            stream.flush()
            os.fsync(stream.fileno())
        os.replace(temporary, path)
        directory = os.open(path.parent, os.O_RDONLY)
        try:
            os.fsync(directory)
        finally:
            os.close(directory)
    finally:
        with contextlib.suppress(FileNotFoundError):
            os.unlink(temporary)


def load_json(path: Path):
    try:
        return json.loads(Path(path).read_bytes())
    except (OSError, ValueError):
        raise VaultError("cannot_read_input_json") from None


def valid_integer(value, minimum=0) -> bool:
    return type(value) is int and minimum <= value <= MAX_SAFE_INTEGER


def release_configuration(value) -> list[dict]:
    if not isinstance(value, list) or len(value) != 4:
        raise VaultError("four_release_ids_required")
    if any(not isinstance(row, dict) or not valid_integer(row.get("id"), 1) or not isinstance(row.get("tag_name"), str) for row in value):
        raise VaultError("invalid_release_configuration")
    result = sorted(({"id": row["id"], "tag_name": row["tag_name"]} for row in value), key=lambda row: row["tag_name"])
    if len({row["id"] for row in result}) != 4 or SOURCE_RELEASE_ID in {row["id"] for row in result}:
        raise VaultError("invalid_release_ids")
    if [row["tag_name"] for row in result] != [f"{TAG_PREFIX}{index:02d}" for index in range(1, 5)]:
        raise VaultError("invalid_release_tags")
    return result


@dataclasses.dataclass(frozen=True)
class Source:
    bv: str
    bytes: int
    sha256: str
    asset_id: int
    asset_name: str
    ordinal: int
    position: int

    @property
    def chunk_count(self) -> int:
        return math.ceil(self.bytes / CHUNK_SIZE)


def load_sources(manifest_path: Path, receipts_dir: Path) -> list[Source]:
    document = load_json(manifest_path)
    rows = document.get("items") if isinstance(document, dict) else None
    if not isinstance(rows, list):
        raise VaultError("invalid_source_manifest")
    result, seen, ordinal = [], set(), 0
    for position, row in enumerate(rows):
        if not isinstance(row, dict) or not isinstance(row.get("id"), str) or not BV_RE.fullmatch(row["id"]) or row["id"] in seen:
            raise VaultError("invalid_source_id")
        bv = row["id"]
        if not valid_integer(row.get("bytes"), 6) or not isinstance(row.get("sha256"), str) or not SHA_RE.fullmatch(row["sha256"]):
            raise VaultError("invalid_source_digest_or_size")
        receipt = load_json(Path(receipts_dir) / (bv + ".json"))
        asset = receipt.get("asset", {}) if isinstance(receipt, dict) else {}
        name = asset.get("name")
        expected_url = f"https://github.com/{REPOSITORY}/releases/download/{SOURCE_TAG}/{name}"
        if not isinstance(name, str) or not SOURCE_NAME_RE.fullmatch(name) or row.get("pdfUrl") != expected_url:
            raise VaultError("invalid_sealed_source_url")
        if (receipt.get("bv") != bv or receipt.get("release_id") != SOURCE_RELEASE_ID
            or receipt.get("verified") is not True or receipt.get("password_protected") is not True
            or receipt.get("size_bytes") != row["bytes"] or receipt.get("sha256") != row["sha256"]
            or asset.get("size") != row["bytes"] or asset.get("digest") != "sha256:" + row["sha256"]
            or asset.get("state") != "uploaded" or not valid_integer(asset.get("id"), 1)):
            raise VaultError("source_receipt_mismatch")
        result.append(Source(bv, row["bytes"], row["sha256"], asset["id"], name, ordinal, position))
        ordinal += result[-1].chunk_count
        seen.add(bv)
    if len(result) != EXPECTED_FILES or ordinal != EXPECTED_CHUNKS or sum(row.bytes for row in result) != EXPECTED_BYTES:
        raise VaultError("production_manifest_totals_mismatch")
    if len({row.asset_id for row in result}) != len(result) or len({row.sha256 for row in result}) != len(result):
        raise VaultError("duplicate_source_asset_or_digest")
    return result


def source_fingerprint(sources: list[Source]) -> str:
    return hashlib.sha256(canonical([dataclasses.asdict(row) for row in sources])).hexdigest()


def chunk_iv(prefix: bytes, index: int) -> bytes:
    if len(prefix) != 8 or type(index) is not int or not 0 <= index < 2 ** 32:
        raise VaultError("invalid_chunk_nonce")
    return prefix + index.to_bytes(4, "big")


def chunk_aad(file_id: str, index: int, file_bytes: int, plain_length: int) -> bytes:
    if not isinstance(file_id, str) or not FILE_RE.fullmatch(file_id) or type(index) is not int or not 0 <= index < 2 ** 32:
        raise VaultError("invalid_chunk_identity")
    if not valid_integer(file_bytes, 1) or not valid_integer(plain_length, 1) or plain_length > CHUNK_SIZE:
        raise VaultError("invalid_chunk_lengths")
    return f"{FORMAT}|{file_id}|{index}|{file_bytes}|{plain_length}".encode("utf-8")


def seal_chunk(file_state: dict, index: int, plaintext: bytes) -> tuple[bytes, int]:
    expected = min(CHUNK_SIZE, file_state["bytes"] - index * CHUNK_SIZE)
    if len(plaintext) != expected or expected < 1:
        raise VaultError("source_chunk_length_mismatch")
    key, prefix = unb64u(file_state["key"], 32), unb64u(file_state["noncePrefix"], 8)
    iv = chunk_iv(prefix, index)
    aad = chunk_aad(file_state["fileId"], index, file_state["bytes"], len(plaintext))
    cipher = AESGCM(key).encrypt(iv, plaintext, aad)
    if AESGCM(key).decrypt(iv, cipher, aad) != plaintext:
        raise VaultError("local_cipher_roundtrip_failed")
    wrapper = b'window.__jiumengChunk("' + file_state["fileId"].encode("ascii") + b'",' + str(index).encode("ascii") + b',"' + base64.b64encode(cipher) + b'");\n'
    return wrapper, len(cipher)


def new_file_state(source: Source, releases: list[dict]) -> dict:
    file_id, key, prefix = secrets.token_hex(16), secrets.token_bytes(32), secrets.token_bytes(8)
    chunks = []
    for index in range(source.chunk_count):
        ordinal = source.ordinal + index
        release = releases[ordinal // ASSETS_PER_RELEASE]
        name = f"{file_id}-{index:05d}.js"
        chunks.append({"index": index, "ordinal": ordinal, "releaseId": release["id"], "assetName": name,
                       "url": f"https://github.com/{REPOSITORY}/releases/download/{release['tag_name']}/{name}",
                       "cipherBytes": min(CHUNK_SIZE, source.bytes - index * CHUNK_SIZE) + 16,
                       "verified": False, "wrapperSha256": None, "wrapperBytes": None, "assetId": None})
    return {"fileId": file_id, "key": b64u(key), "noncePrefix": b64u(prefix), "bytes": source.bytes,
            "sha256": source.sha256, "chunkSize": CHUNK_SIZE, "chunks": chunks,
            "sourceVerified": True, "sourceVerifiedAt": now()}


class Checkpoint:
    def __init__(self, path: Path, password: str, sources: list[Source], releases: list[dict], *, create: bool):
        self.path, self.lock = Path(path), threading.RLock()
        self.fingerprint = source_fingerprint(sources)
        self.sources, self.releases = sources, releases
        if self.path.exists():
            self.data, self.salt, self.key = open_envelope(load_json(self.path), password, CHECKPOINT_AAD)
        elif create:
            self.salt = secrets.token_bytes(16)
            self.key = derive_key(password, self.salt)
            self.data = {"format": FORMAT, "kind": "checkpoint", "manifestFingerprint": self.fingerprint,
                         "releases": releases, "createdAt": now(), "files": {}, "failures": {}, "finalVerifiedAt": None}
        else:
            raise VaultError("checkpoint_missing")
        if (self.data.get("format") != FORMAT or self.data.get("kind") != "checkpoint"
            or self.data.get("manifestFingerprint") != self.fingerprint or self.data.get("releases") != releases
            or not isinstance(self.data.get("files"), dict) or not isinstance(self.data.get("failures"), dict)):
            raise VaultError("checkpoint_plan_mismatch")
        by_id = {source.bv: source for source in sources}
        if not set(self.data["files"]).issubset(by_id):
            raise VaultError("checkpoint_unknown_file")
        used_ids = set()
        for bv, state in self.data["files"].items():
            self.validate_file(by_id[bv], state)
            if state["fileId"] in used_ids:
                raise VaultError("duplicate_file_identity")
            used_ids.add(state["fileId"])
        if create and not self.path.exists():
            self.save()

    def validate_file(self, source: Source, state: dict) -> None:
        if not isinstance(state, dict) or not FILE_RE.fullmatch(str(state.get("fileId", ""))):
            raise VaultError("checkpoint_invalid_file")
        unb64u(state.get("key"), 32)
        unb64u(state.get("noncePrefix"), 8)
        if (state.get("bytes") != source.bytes or state.get("sha256") != source.sha256
            or state.get("chunkSize") != CHUNK_SIZE or state.get("sourceVerified") is not True
            or not isinstance(state.get("chunks"), list) or len(state["chunks"]) != source.chunk_count):
            raise VaultError("checkpoint_file_mismatch")
        for index, chunk in enumerate(state["chunks"]):
            ordinal = source.ordinal + index
            release = self.releases[ordinal // ASSETS_PER_RELEASE]
            name = f"{state['fileId']}-{index:05d}.js"
            url = f"https://github.com/{REPOSITORY}/releases/download/{release['tag_name']}/{name}"
            if (chunk.get("index") != index or chunk.get("ordinal") != ordinal or chunk.get("releaseId") != release["id"]
                or chunk.get("assetName") != name or chunk.get("url") != url
                or chunk.get("cipherBytes") != min(CHUNK_SIZE, source.bytes - index * CHUNK_SIZE) + 16):
                raise VaultError("checkpoint_chunk_mismatch")
            if chunk.get("wrapperSha256") is not None and (not SHA_RE.fullmatch(str(chunk["wrapperSha256"])) or not valid_integer(chunk.get("wrapperBytes"), 1)):
                raise VaultError("checkpoint_wrapper_mismatch")
            if chunk.get("verified") is True and (not valid_integer(chunk.get("assetId"), 1) or not chunk.get("wrapperSha256")):
                raise VaultError("checkpoint_receipt_missing")

    def save(self) -> None:
        with self.lock:
            self.data["updatedAt"] = now()
            atomic_json(self.path, envelope(self.data, "unused", CHECKPOINT_AAD, salt=self.salt, key=self.key))

    def snapshot(self) -> dict:
        with self.lock:
            return json.loads(json.dumps(self.data))

    def file(self, source: Source) -> dict | None:
        with self.lock:
            value = self.data["files"].get(source.bv)
            return json.loads(json.dumps(value)) if value else None

    def ensure_file(self, source: Source) -> dict:
        with self.lock:
            if source.bv not in self.data["files"]:
                self.data["files"][source.bv] = new_file_state(source, self.releases)
            self.data["files"][source.bv]["sourceVerifiedAt"] = now()
            self.data["finalVerifiedAt"] = None
            self.save()  # Keys/nonce are durable BEFORE any network mutation.
            return self.file(source)

    def prepared(self, source: Source, index: int, wrapper: bytes, cipher_bytes: int) -> dict:
        with self.lock:
            chunk = self.data["files"][source.bv]["chunks"][index]
            digest = hashlib.sha256(wrapper).hexdigest()
            if cipher_bytes != chunk["cipherBytes"]:
                raise VaultError("cipher_size_mismatch")
            if chunk.get("wrapperSha256") not in (None, digest) or chunk.get("wrapperBytes") not in (None, len(wrapper)):
                raise VaultError("immutable_ciphertext_changed")
            chunk.update(wrapperSha256=digest, wrapperBytes=len(wrapper))
            self.save()
            return dict(chunk)

    def verified(self, source: Source, index: int, asset: dict) -> None:
        with self.lock:
            chunk = self.data["files"][source.bv]["chunks"][index]
            validate_asset(chunk, asset)
            chunk.update(verified=True, assetId=asset["id"], verifiedAt=now())
            self.data["failures"].pop(source.bv, None)
            self.save()

    def failure(self, source: Source, code: str) -> None:
        with self.lock:
            self.data["failures"][source.bv] = {"code": code, "at": now()}
            self.save()


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


class RejectAllCookies(http.cookiejar.DefaultCookiePolicy):
    def set_ok(self, cookie, request):
        return False

    def return_ok(self, cookie, request):
        return False


class HttpxResponse:
    """Bounded, raw-byte urllib-style reads over an HTTPX streaming response."""
    def __init__(self, response, transport_errors):
        self.response, self.transport_errors = response, transport_errors
        self.status, self.headers = response.status_code, response.headers
        self.iterator = response.iter_raw(chunk_size=64 * 1024)
        self.buffer, self.done, self.closed = bytearray(), False, False

    def read(self, size=-1):
        if self.closed:
            raise ValueError("read of closed response")
        if size == 0:
            return b""
        try:
            while not self.done and (size < 0 or len(self.buffer) < size):
                try:
                    self.buffer.extend(next(self.iterator))
                except StopIteration:
                    self.done = True
        except self.transport_errors:
            self.close()
            raise urllib.error.URLError("httpx streaming transport failure") from None
        amount = len(self.buffer) if size < 0 else min(size, len(self.buffer))
        result = bytes(self.buffer[:amount])
        del self.buffer[:amount]
        return result

    def close(self):
        if not self.closed:
            self.closed = True
            self.buffer.clear()
            self.response.close()

    def __enter__(self):
        return self

    def __exit__(self, *_):
        self.close()


class HttpxOpener:
    """Per-thread pools with the SAME proxy selection and CA as urllib.

    Authorization is provided per request by GitHub.request, never as a client
    default. Redirects and cookie persistence are disabled. Explicit proxy
    selection avoids initializing an unused ALL_PROXY/SOCKS transport.
    """
    def __init__(self, *, client_factory=None, proxy_resolver=None):
        try:
            import httpx
        except ImportError:
            raise VaultError("httpx_transport_not_installed") from None
        self.httpx = httpx
        self.client_factory = client_factory or httpx.Client
        self.proxy_resolver = proxy_resolver or self.proxy_for
        self.local = threading.local()
        self.lock, self.clients, self.closed = threading.Lock(), [], False
        self.ssl_context = ssl.create_default_context()

    @staticmethod
    def proxy_for(url):
        host = urllib.parse.urlsplit(url).hostname
        return None if urllib.request.proxy_bypass(host) else urllib.request.getproxies().get("https")

    def client_for(self, url):
        if self.closed:
            raise VaultError("httpx_transport_closed")
        proxy = self.proxy_resolver(url)
        if not hasattr(self.local, "clients"):
            self.local.clients = {}
        if proxy not in self.local.clients:
            jar = http.cookiejar.CookieJar(policy=RejectAllCookies())
            client = self.client_factory(proxy=proxy, trust_env=False, verify=self.ssl_context,
                                         http2=False, follow_redirects=False, timeout=90,
                                         cookies=jar,
                                         limits=self.httpx.Limits(max_connections=4, max_keepalive_connections=4, keepalive_expiry=60))
            with self.lock:
                if self.closed:
                    client.close()
                    raise VaultError("httpx_transport_closed")
                self.clients.append(client)
            self.local.clients[proxy] = client
        return self.local.clients[proxy]

    def open(self, request, timeout=90):
        client = self.client_for(request.full_url)
        try:
            outgoing = client.build_request(request.get_method(), request.full_url,
                                            headers=dict(request.header_items()), content=request.data, timeout=timeout)
            response = client.send(outgoing, stream=True, follow_redirects=False)
        except self.httpx.TransportError:
            raise urllib.error.URLError("httpx request transport failure") from None
        return HttpxResponse(response, (self.httpx.TransportError,))

    def close(self):
        with self.lock:
            if self.closed:
                return
            self.closed = True
            clients, self.clients = self.clients, []
        for client in clients:
            client.close()


class UploadPacer:
    """One rolling budget and smooth minimum interval for workers and retries."""
    def __init__(self, *, history=(), on_admit=None, clock=time.time, limit=60, window=60, min_interval=1.0):
        self.history = collections.deque(sorted(history))
        self.on_admit, self.clock, self.limit, self.window = on_admit, clock, limit, window
        self.min_interval = min_interval
        self.lock = threading.Lock()

    def acquire(self, stop, wait):
        while True:
            if stop.is_set():
                raise VaultError("interrupted")
            with self.lock:
                current = self.clock()
                while self.history and self.history[0] <= current - self.window:
                    self.history.popleft()
                budget_delay = self.window - (current - self.history[0]) + 0.01 if len(self.history) >= self.limit else 0.0
                interval_delay = self.history[-1] + self.min_interval - current if self.history else 0.0
                delay = max(0.0, budget_delay, interval_delay)
                if delay <= 0:
                    self.history.append(current)
                    if self.on_admit:
                        self.on_admit(list(self.history))
                    return
                reason = "upload_minute_budget" if budget_delay >= interval_delay else "upload_spacing"
            wait(delay, reason)


class UploadResponse:
    """Keep the single POST slot until its response is consumed and closed."""
    def __init__(self, response, release):
        self.response, self.release = response, release
        self.status, self.headers = response.status, response.headers
        self.closed = False

    def read(self, size=-1):
        try:
            return self.response.read(size)
        except BaseException:
            self.close()
            raise

    def close(self):
        if not self.closed:
            self.closed = True
            try:
                self.response.close()
            finally:
                self.release()

    def __enter__(self):
        return self

    def __exit__(self, *_):
        self.close()


def retry_delay(headers, *, default=60.0, clock=time.time) -> float:
    delays = []
    retry = headers.get("Retry-After")
    if retry:
        try:
            seconds = float(retry)
            if math.isfinite(seconds):
                delays.append(max(0.0, seconds))
        except (ValueError, TypeError):
            try:
                seconds = email.utils.parsedate_to_datetime(retry).timestamp() - clock()
                if math.isfinite(seconds):
                    delays.append(max(0.0, seconds))
            except (ValueError, TypeError, OverflowError):
                pass
    if headers.get("X-RateLimit-Remaining") == "0":
        try:
            reset = headers.get("X-RateLimit-Reset")
            if reset is not None:
                seconds = float(reset) - clock()
                if math.isfinite(seconds):
                    delays.append(max(0.0, seconds) + 1.0)
        except (ValueError, TypeError):
            pass
    # If both headers apply, neither server deadline may be shortened.
    return max(delays) if delays else default


class GitHub:
    def __init__(self, token: str, stop: threading.Event, *, retries=6, max_rate_wait=3600, opener=None, transport="urllib", clock=None, monotonic=None):
        self._token, self.stop = token, stop
        self.retries, self.max_rate_wait = retries, max_rate_wait
        self.clock, self.monotonic = clock or time.time, monotonic or time.monotonic
        if transport not in {"urllib", "httpx"}:
            raise VaultError("invalid_http_transport")
        self.opener = opener if opener is not None else (HttpxOpener() if transport == "httpx" else urllib.request.build_opener(NoRedirect()))
        self.transport = transport
        self.upload_pacer = UploadPacer(clock=self.clock)
        self.upload_lock, self.last_upload_start = threading.Lock(), None
        self.rate_lock, self.not_before = threading.Lock(), 0.0
        self.checkpoint = None
        self.metrics_lock = threading.Lock()
        self.requests, self.retry_count = 0, 0

    def close(self):
        close = getattr(self.opener, "close", None)
        if close:
            close()

    def bind_upload_checkpoint(self, checkpoint):
        snapshot = checkpoint.snapshot()
        history = snapshot.get("uploadAttemptTimes")
        current = self.clock()
        not_before = snapshot.get("githubNotBefore", 0.0)
        if type(not_before) not in (int, float) or not math.isfinite(not_before) or not 0 <= not_before <= MAX_SAFE_INTEGER:
            raise VaultError("invalid_checkpoint_cooldown")
        if history is None:
            # Older checkpoints did not record POST starts. A recent checkpoint
            # update conservatively fills the prior minute until it ages out,
            # so switching transports/restarting never resets the upload budget.
            try:
                last = dt.datetime.fromisoformat(snapshot["updatedAt"]).timestamp()
            except (KeyError, TypeError, ValueError):
                last = current
            history = [last] * 60 if snapshot["files"] and last > current - 60 else []
        if not isinstance(history, list) or len(history) > 60 or any(type(value) not in (int, float) or not math.isfinite(value) for value in history):
            raise VaultError("invalid_checkpoint_upload_budget")
        history = [value for value in history if value > current - 60]

        def persist(values):
            with checkpoint.lock:
                checkpoint.data["uploadAttemptTimes"] = values
                checkpoint.save()

        with self.rate_lock:
            self.checkpoint = checkpoint
            self.not_before = max(self.not_before, not_before)
        persist(history)
        self.upload_pacer = UploadPacer(history=history, on_admit=persist, clock=self.clock)

    def defer_requests(self, seconds):
        """Record the longest known deadline before waiting OR raising."""
        with self.rate_lock:
            deadline = self.clock() + max(0.0, seconds)
            if deadline > self.not_before:
                self.not_before = deadline
                if self.checkpoint is not None:
                    with self.checkpoint.lock:
                        self.checkpoint.data["githubNotBefore"] = deadline
                        self.checkpoint.save()

    @staticmethod
    def cooldown_diagnostic(status, attempt, delay, headers):
        # Only explicitly recognized quota families may enter public logs.
        known_resources = {"core", "search", "code_search", "graphql", "integration_manifest",
                           "actions_runner_registration", "scim", "source_import",
                           "code_scanning_upload", "dependency_snapshots"}
        fields = {"status": status, "retryAttempt": attempt, "waitSeconds": math.ceil(delay)}
        resource = headers.get("X-RateLimit-Resource")
        if resource in known_resources:
            fields["rateResource"] = resource
        emit("github_cooldown", **fields)

    def wait_for_quota(self):
        while True:
            with self.rate_lock:
                delay = max(0.0, self.not_before - self.clock())
            if delay <= 0:
                return
            self.wait(delay, "github_remaining_quota")

    @classmethod
    def authenticated(cls, stop, **options):
        try:
            result = subprocess.run(["gh", "auth", "token"], stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=20, check=False)
        except (OSError, subprocess.TimeoutExpired):
            raise VaultError("github_auth_unavailable") from None
        token = result.stdout.decode("utf-8", errors="strict").strip()
        if result.returncode or not token or any(character.isspace() for character in token):
            raise VaultError("github_auth_unavailable")
        return cls(token, stop, **options)

    def wait(self, seconds: float, reason: str) -> None:
        if seconds > self.max_rate_wait:
            raise VaultError("rate_limit_wait_exceeds_configured_maximum")
        if seconds > 0:
            emit("waiting", reason=reason, seconds=math.ceil(seconds))
        deadline, notice = self.monotonic() + max(0, seconds), self.monotonic() + 30
        while self.monotonic() < deadline:
            if self.stop.wait(min(5, max(0, deadline - self.monotonic()))):
                raise VaultError("interrupted")
            if self.monotonic() >= notice:
                emit("waiting", reason=reason, seconds=math.ceil(max(0, deadline - self.monotonic())))
                notice = self.monotonic() + 30

    def request(self, url: str, *, method="GET", body=None, accept="application/vnd.github+json", content_type=None, authenticated=True):
        parsed = urllib.parse.urlsplit(url)
        allowed = {"api.github.com", "uploads.github.com"} if authenticated else {"release-assets.githubusercontent.com"}
        if parsed.scheme != "https" or parsed.hostname not in allowed or parsed.username or parsed.password or parsed.port:
            raise VaultError("unapproved_http_destination")
        upload = authenticated and parsed.hostname == "uploads.github.com" and method == "POST"
        if not upload:
            return self._request(url, method=method, body=body, accept=accept, content_type=content_type, authenticated=authenticated)
        # Serial POSTs include retries and response consumption. GETs never
        # take this lock and can download concurrently outside cooldowns.
        while not self.stop.is_set():
            if self.upload_lock.acquire(timeout=0.25):
                break
        else:
            raise VaultError("interrupted")
        try:
            response = self._request(url, method=method, body=body, accept=accept,
                                     content_type=content_type, authenticated=authenticated, upload=True)
            return UploadResponse(response, self.upload_lock.release)
        except BaseException:
            self.upload_lock.release()
            raise

    def _request(self, url, *, method, body, accept, content_type, authenticated, upload=False):
        for attempt in range(self.retries + 1):
            if self.stop.is_set():
                raise VaultError("interrupted")
            if authenticated:
                self.wait_for_quota()
            if upload:
                self.upload_pacer.acquire(self.stop, self.wait)
                # Another worker may learn a longer Retry-After while this one
                # is waiting for its upload slot.
                self.wait_for_quota()
                # Persisting the rolling budget can take time. Measure the
                # actual starts separately so varying disk latency cannot
                # turn admitted slots into a burst of network requests.
                while self.last_upload_start is not None:
                    delay = self.last_upload_start + 1.0 - self.monotonic()
                    if delay <= 0:
                        break
                    self.wait(delay, "upload_spacing")
                self.wait_for_quota()
            headers = {"Accept": accept, "Accept-Encoding": "identity", "User-Agent": "jiumeng-vault-migration/1"}
            if authenticated:
                headers.update({"Authorization": "Bearer " + self._token, "X-GitHub-Api-Version": "2022-11-28"})
            if content_type:
                headers["Content-Type"] = content_type
            req = urllib.request.Request(url, data=body, headers=headers, method=method)
            with self.metrics_lock:
                self.requests += 1
            try:
                if upload:
                    self.last_upload_start = self.monotonic()
                response = self.opener.open(req, timeout=90)
            except urllib.error.HTTPError as error:
                response = error
            except (urllib.error.URLError, TimeoutError, OSError):
                if attempt == self.retries:
                    raise VaultError("github_transport_failure") from None
                with self.metrics_lock:
                    self.retry_count += 1
                self.wait(min(30, 2 ** attempt), "transport_retry")
                continue
            status = response.status
            exhausted = authenticated and response.headers.get("X-RateLimit-Remaining") == "0"
            advised_wait = response.headers.get("Retry-After") is not None
            rate_limited = status == 429 or (status == 403 and (advised_wait or exhausted))
            fallback = min(3600.0, 60.0 * 2 ** attempt)
            delay = None
            # Header/status evidence is sufficient: preserve it even if
            # reading the error body fails, or this is the final attempt.
            if exhausted or (status >= 400 and (rate_limited or advised_wait)):
                delay = retry_delay(response.headers, default=fallback, clock=self.clock)
                self.defer_requests(delay)
            if 200 <= status < 400:
                if delay is not None:
                    self.cooldown_diagnostic(status, attempt, delay, response.headers)
                return response
            try:
                error_body = response.read(64 * 1024)
            except (urllib.error.URLError, TimeoutError, OSError):
                error_body = b""
            finally:
                response.close()
            rate_limited = rate_limited or (status == 403 and b"rate limit" in error_body.lower())
            if rate_limited and delay is None:
                delay = retry_delay(response.headers, default=fallback, clock=self.clock)
                self.defer_requests(delay)
            if delay is not None:
                self.cooldown_diagnostic(status, attempt, delay, response.headers)
            retryable = rate_limited or status in {408, 500, 502, 503, 504}
            if not retryable or attempt == self.retries:
                raise HttpFailure(status)
            with self.metrics_lock:
                self.retry_count += 1
            if delay is None:
                delay = min(30, 2 ** attempt)
            self.wait(delay, "github_rate_limit" if rate_limited or exhausted else "github_retry")
        raise VaultError("unreachable_http_state")

    def json(self, path: str, *, method="GET", body=None, upload=False):
        base = "https://uploads.github.com" if upload else "https://api.github.com"
        try:
            with self.request(base + path, method=method, body=body,
                              content_type="application/javascript" if upload else None) as response:
                if not 200 <= response.status < 300:
                    raise VaultError("unexpected_api_redirect")
                payload = response.read(16 * 1024 * 1024 + 1)
                if len(payload) > 16 * 1024 * 1024:
                    raise VaultError("api_response_too_large")
                try:
                    return json.loads(payload)
                except (ValueError, UnicodeError):
                    raise VaultError("invalid_github_response") from None
        except (urllib.error.URLError, TimeoutError, OSError):
            raise VaultError("github_transport_failure") from None

    def release(self, release_id: int):
        return self.json(f"/repos/{REPOSITORY}/releases/{release_id}")

    def assets(self, release_id: int) -> dict:
        result = {}
        for page in range(1, 12):
            rows = self.json(f"/repos/{REPOSITORY}/releases/{release_id}/assets?per_page=100&page={page}")
            if not isinstance(rows, list):
                raise VaultError("invalid_asset_listing")
            for row in rows:
                if not isinstance(row, dict) or not isinstance(row.get("name"), str) or row["name"] in result:
                    raise VaultError("duplicate_or_invalid_remote_asset")
                result[row["name"]] = row
            if len(rows) < 100:
                return result
        raise VaultError("remote_release_asset_limit_exceeded")

    def upload(self, release_id: int, name: str, payload: bytes):
        path = f"/repos/{REPOSITORY}/releases/{release_id}/assets?" + urllib.parse.urlencode({"name": name})
        return self.json(path, method="POST", body=payload, upload=True)

    def source_response(self, source: Source):
        url = f"https://api.github.com/repos/{REPOSITORY}/releases/assets/{source.asset_id}"
        for hop in range(4):
            response = self.request(url, accept="application/octet-stream", authenticated=(hop == 0))
            if response.status == 200:
                return response
            location = response.headers.get("Location")
            # Consume a small redirect body to release a reusable connection.
            # Oversized or broken bodies are closed, never exposed or followed
            # automatically; the destination checks below remain authoritative.
            with contextlib.suppress(urllib.error.URLError, OSError):
                response.read(64 * 1024 + 1)
            response.close()
            if response.status not in {301, 302, 303, 307, 308} or not location or hop == 3:
                raise VaultError("invalid_source_redirect")
            target = urllib.parse.urlsplit(urllib.parse.urljoin(url, location))
            if target.scheme != "https" or target.hostname != "release-assets.githubusercontent.com" or target.username or target.password or target.port:
                raise VaultError("unapproved_source_redirect")
            url = target.geturl()
        raise VaultError("invalid_source_redirect")


def validate_asset(chunk: dict, asset: dict) -> None:
    if (not isinstance(asset, dict) or not valid_integer(asset.get("id"), 1)
        or asset.get("name") != chunk["assetName"] or asset.get("state") != "uploaded"
        or asset.get("size") != chunk["wrapperBytes"] or asset.get("digest") != "sha256:" + str(chunk["wrapperSha256"])
        or asset.get("content_type", "").split(";")[0].strip().lower() not in {"application/javascript", "text/javascript"}):
        raise VaultError("remote_wrapper_digest_size_or_mime_mismatch")


@contextlib.contextmanager
def verified_source(client, source: Source, work_dir: Path, stop: threading.Event):
    work_dir.mkdir(parents=True, exist_ok=True)
    if shutil.disk_usage(work_dir).free < source.bytes + 128 * 1024 * 1024:
        raise VaultError("insufficient_temporary_disk_space")
    descriptor, name = tempfile.mkstemp(prefix="jm-source-", suffix=".part", dir=work_dir)
    path = Path(name)
    try:
        os.fchmod(descriptor, 0o600)
        digest, received, signature = hashlib.sha256(), 0, b""
        with os.fdopen(descriptor, "w+b") as output:
            with client.source_response(source) as response:
                length = response.headers.get("Content-Length")
                encoding = response.headers.get("Content-Encoding")
                if (length is not None and (not length.isdecimal() or int(length) != source.bytes)) or encoding not in (None, "identity"):
                    raise VaultError("source_http_size_or_encoding_mismatch")
                while True:
                    if stop.is_set():
                        raise VaultError("interrupted")
                    block = response.read(min(1024 * 1024, source.bytes - received + 1))
                    if not block:
                        break
                    if len(signature) < 5:
                        signature = (signature + block)[:5]
                    received += len(block)
                    if received > source.bytes:
                        raise VaultError("source_size_mismatch")
                    digest.update(block)
                    output.write(block)
            if received != source.bytes or digest.hexdigest() != source.sha256 or signature != b"%PDF-":
                raise VaultError("source_digest_size_or_pdf_mismatch")
            output.flush()
            output.seek(0)
            yield output
    finally:
        with contextlib.suppress(FileNotFoundError):
            path.unlink()


class ReaderHtmlValidator(html.parser.HTMLParser):
    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.invalid = False
        self.preview_ids, self.download_ids = [], []
        self.lock_buttons = 0

    def handle_starttag(self, tag, attrs):
        values = dict(attrs)
        if tag in {"script", "iframe", "object", "embed", "base", "meta", "link", "style", "html", "head", "body"}:
            self.invalid = True
        for key, value in attrs:
            if key.lower().startswith("on") or key in {"srcdoc", "formaction"}:
                self.invalid = True
            if key in {"href", "src", "action", "xlink:href"} and value:
                normalized = re.sub(r"[\x00-\x20]", "", value).lower()
                if normalized.startswith(("javascript:", "data:", "vbscript:")):
                    self.invalid = True
        if "data-jm-preview" in values:
            self.preview_ids.append(values["data-jm-preview"])
        if "data-jm-download" in values:
            self.download_ids.append(values["data-jm-download"])
        if "data-jm-lock" in values:
            self.lock_buttons += 1

    handle_startendtag = handle_starttag


def validate_reader_html(markup: str, sources: list[Source]) -> None:
    if not isinstance(markup, str) or len(markup.encode("utf-8")) > 8 * 1024 * 1024:
        raise VaultError("invalid_reader_markup_size")
    lowered = markup.lower()
    if any(value in lowered for value in ("chatgpt.site", "/internal/", "/auth/", "releases/download/")):
        raise VaultError("reader_contains_old_or_direct_file_url")
    validator = ReaderHtmlValidator()
    try:
        validator.feed(markup)
    except Exception:
        raise VaultError("invalid_reader_markup") from None
    ids = {source.bv for source in sources}
    if (validator.invalid or set(validator.preview_ids) != ids or set(validator.download_ids) != ids
        or len(validator.preview_ids) != len(ids) or len(validator.download_ids) != len(ids) or validator.lock_buttons < 1):
        raise VaultError("reader_markup_controls_or_safety_mismatch")


def public_descriptor(state: dict) -> dict:
    return {key: state[key] for key in ("fileId", "key", "noncePrefix", "bytes", "sha256", "chunkSize")} | {
        "chunks": [{key: chunk[key] for key in ("index", "url", "cipherBytes")} for chunk in state["chunks"]]
    }


class Migrator:
    def __init__(self, client, checkpoint: Checkpoint, sources: list[Source], releases: list[dict], work_dir: Path, report: Path, stop: threading.Event):
        self.client, self.checkpoint, self.sources, self.releases = client, checkpoint, sources, releases
        self.work_dir, self.report, self.stop = Path(work_dir), Path(report), stop
        self.remote, self.remote_lock = {}, threading.RLock()
        self.report_lock = threading.Lock()

    def audit(self, phase: str, *, complete=False, errors=0) -> dict:
        with self.report_lock:
            return self._audit(phase, complete=complete, errors=errors)

    def _audit(self, phase: str, *, complete=False, errors=0) -> dict:
        snapshot = self.checkpoint.snapshot()
        states = list(snapshot["files"].values())
        chunks = [chunk for state in states for chunk in state["chunks"]]
        result = {"format": FORMAT, "phase": phase, "updatedAt": now(), "manifestFingerprint": self.checkpoint.fingerprint,
                  "filesTotal": len(self.sources), "sourceBytesTotal": sum(source.bytes for source in self.sources),
                  "chunksTotal": sum(source.chunk_count for source in self.sources),
                  "sourceFilesVerified": sum(state.get("sourceVerified") is True for state in states),
                  "filesComplete": sum(all(chunk.get("verified") is True for chunk in state["chunks"]) for state in states),
                  "chunksVerified": sum(chunk.get("verified") is True for chunk in chunks),
                  "wrapperBytesVerified": sum(chunk.get("wrapperBytes", 0) or 0 for chunk in chunks if chunk.get("verified") is True),
                  "errorCount": errors or len(snapshot["failures"]), "complete": complete,
                  "finalVerifiedAt": snapshot.get("finalVerifiedAt"),
                  "apiRequestsThisRun": getattr(self.client, "requests", 0), "retriesThisRun": getattr(self.client, "retry_count", 0),
                  "transport": getattr(self.client, "transport", "synthetic"), "uploadAttemptsPerMinuteLimit": 60,
                  "releases": [{"id": release["id"], "tag_name": release["tag_name"],
                                "expectedChunks": sum((source.ordinal + index) // ASSETS_PER_RELEASE == number for source in self.sources for index in range(source.chunk_count)),
                                "verifiedChunks": sum(chunk.get("verified") is True and chunk["releaseId"] == release["id"] for chunk in chunks)} for number, release in enumerate(self.releases)]}
        atomic_json(self.report, result)
        return result

    def refresh_remote(self) -> None:
        source_release = self.client.release(SOURCE_RELEASE_ID)
        if source_release.get("id") != SOURCE_RELEASE_ID or source_release.get("tag_name") != SOURCE_TAG or source_release.get("draft") is not True:
            raise VaultError("original_pdf_release_must_stay_draft")
        snapshot = self.checkpoint.snapshot()
        allowed = {release["id"]: set() for release in self.releases}
        for state in snapshot["files"].values():
            for chunk in state["chunks"]:
                allowed[chunk["releaseId"]].add(chunk["assetName"])
        for release in self.releases:
            actual = self.client.release(release["id"])
            if actual.get("id") != release["id"] or actual.get("tag_name") != release["tag_name"]:
                raise VaultError("target_release_id_or_tag_mismatch")
            assets = self.client.assets(release["id"])
            if len(assets) > ASSETS_PER_RELEASE or not set(assets).issubset(allowed[release["id"]]):
                raise VaultError("unexpected_assets_in_target_release")
            self.remote[release["id"]] = assets

    def recorded_chunk_exists(self, chunk: dict) -> bool:
        with self.remote_lock:
            asset = self.remote.get(chunk["releaseId"], {}).get(chunk["assetName"])
        if asset is None:
            return False
        if chunk.get("wrapperSha256") is None:
            return False
        validate_asset(chunk, asset)
        if chunk.get("assetId") is not None and chunk["assetId"] != asset["id"]:
            raise VaultError("remote_asset_identity_changed")
        return True

    def file_done(self, source: Source) -> bool:
        state = self.checkpoint.file(source)
        return bool(state and all(chunk.get("verified") is True and self.recorded_chunk_exists(chunk) for chunk in state["chunks"]))

    def upload_chunk(self, chunk: dict, payload: bytes) -> dict:
        with self.remote_lock:
            existing = self.remote.get(chunk["releaseId"], {}).get(chunk["assetName"])
        if existing is not None:
            validate_asset(chunk, existing)
            return existing
        try:
            asset = self.client.upload(chunk["releaseId"], chunk["assetName"], payload)
        except VaultError as error:
            # A timeout may follow a successful POST. Resolve by immutable name;
            # never delete or overwrite an unexpected/partial asset.
            # A definitive rejection, cancellation, or advised wait is not an
            # uncertain write and must not trigger an extra listing request.
            uncertain = (error.code == "github_transport_failure" or
                         isinstance(error, HttpFailure) and error.status in {408, 422, 500, 502, 503, 504})
            if not uncertain:
                raise
            assets = self.client.assets(chunk["releaseId"])
            asset = assets.get(chunk["assetName"])
            if asset is None:
                raise
        validate_asset(chunk, asset)
        with self.remote_lock:
            self.remote.setdefault(chunk["releaseId"], {})[chunk["assetName"]] = asset
        return asset

    def migrate_file(self, source: Source) -> None:
        if self.stop.is_set() or self.file_done(source):
            return
        try:
            # No encryption and no upload occurs until the WHOLE original PDF
            # has matched its sealed size and SHA-256.
            with verified_source(self.client, source, self.work_dir, self.stop) as original:
                state = self.checkpoint.ensure_file(source)
                for index in range(source.chunk_count):
                    if self.stop.is_set():
                        raise VaultError("interrupted")
                    plaintext = original.read(min(CHUNK_SIZE, source.bytes - index * CHUNK_SIZE))
                    chunk = state["chunks"][index]
                    if chunk.get("verified") is True and self.recorded_chunk_exists(chunk):
                        continue
                    wrapper, cipher_bytes = seal_chunk(state, index, plaintext)
                    prepared = self.checkpoint.prepared(source, index, wrapper, cipher_bytes)
                    asset = self.upload_chunk(prepared, wrapper)
                    self.checkpoint.verified(source, index, asset)
                    summary = self.audit("migrating")
                    emit("chunk_verified", chunks=summary["chunksVerified"], total=summary["chunksTotal"], files=summary["filesComplete"])
                    del plaintext, wrapper
                if original.read(1):
                    raise VaultError("source_changed_after_verification")
        except VaultError as error:
            self.checkpoint.failure(source, error.code)
            raise
        except Exception:
            self.checkpoint.failure(source, "unexpected_file_migration_failure")
            raise VaultError("unexpected_file_migration_failure") from None

    def migrate(self, *, workers=2, ids=None, limit=None) -> None:
        self.work_dir.mkdir(parents=True, exist_ok=True)
        selected = [source for source in self.sources if (not ids or source.bv in ids) and not self.file_done(source)]
        if limit is not None:
            selected = selected[:limit]
        if not selected:
            emit("nothing_to_upload")
            return
        required = sum(sorted((source.bytes for source in selected), reverse=True)[:workers]) + 256 * 1024 * 1024
        if shutil.disk_usage(self.work_dir).free < required:
            raise VaultError("insufficient_temporary_disk_space")
        emit("migration_started", selectedFiles=len(selected), workers=workers)
        with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
            pending = {pool.submit(self.migrate_file, source): source for source in selected}
            first_error = None
            for future in concurrent.futures.as_completed(pending):
                try:
                    future.result()
                except VaultError as error:
                    if first_error is None:
                        first_error = error
                        self.stop.set()
                    emit("file_failed", position=pending[future].position, code=error.code)
            if first_error:
                self.audit("failed", errors=1)
                raise first_error

    def verify_all(self) -> bool:
        self.refresh_remote()  # Fresh GitHub listings, not checkpoint assertions.
        snapshot = self.checkpoint.snapshot()
        complete = len(snapshot["files"]) == len(self.sources)
        for source in self.sources:
            state = snapshot["files"].get(source.bv)
            if not state:
                complete = False
                continue
            self.checkpoint.validate_file(source, state)
            for chunk in state["chunks"]:
                if not chunk.get("verified") or not self.recorded_chunk_exists(chunk):
                    complete = False
        with self.checkpoint.lock:
            if complete:
                self.checkpoint.data["finalVerifiedAt"] = now()
                self.checkpoint.data["failures"] = {}
            else:
                self.checkpoint.data["finalVerifiedAt"] = None
                for source in self.sources:
                    state = self.checkpoint.data["files"].get(source.bv)
                    if state:
                        for chunk in state["chunks"]:
                            if chunk.get("verified") and not self.recorded_chunk_exists(chunk):
                                chunk["verified"] = False
            self.checkpoint.save()
        result = self.audit("verified" if complete else "partial", complete=complete)
        emit("verification_finished", complete=complete, files=result["filesComplete"], chunks=result["chunksVerified"], total=result["chunksTotal"])
        return complete

    def write_catalogue(self, password: str, reader_path: Path, output: Path) -> None:
        snapshot = self.checkpoint.snapshot()
        if not snapshot.get("finalVerifiedAt") or len(snapshot["files"]) != len(self.sources) or not all(self.file_done(source) for source in self.sources):
            raise VaultError("catalogue_requires_all_verified_chunks")
        try:
            markup = Path(reader_path).read_text("utf-8")
        except (OSError, UnicodeError):
            raise VaultError("reader_markup_unavailable") from None
        validate_reader_html(markup, self.sources)
        value = {"format": FORMAT, "html": markup, "updatedAt": now(), "count": len(self.sources),
                 "totalBytes": sum(source.bytes for source in self.sources),
                 "files": {source.bv: public_descriptor(snapshot["files"][source.bv]) for source in self.sources}}
        sealed = envelope(value, password, CATALOG_AAD)
        decoded, _, _ = open_envelope(sealed, password, CATALOG_AAD)
        if decoded != value:
            raise VaultError("catalogue_roundtrip_failed")
        wrong_password = "incorrect-" + secrets.token_hex(16)
        if wrong_password == password:
            wrong_password += "-different"
        try:
            open_envelope(sealed, wrong_password, CATALOG_AAD)
        except VaultError:
            pass
        else:
            raise VaultError("catalogue_wrong_password_check_failed")
        # AAD separation and ciphertext tampering must both fail before output.
        for aad, blob in [(CHECKPOINT_AAD, sealed), (CATALOG_AAD, dict(sealed, data=b64u(unb64u(sealed["data"])[:-1] + bytes([unb64u(sealed["data"])[-1] ^ 1]))))]:
            try:
                open_envelope(blob, password, aad)
            except VaultError:
                pass
            else:
                raise VaultError("catalogue_negative_check_failed")
        atomic_json(output, sealed, private=False)
        emit("catalogue_written", files=len(self.sources), chunks=sum(source.chunk_count for source in self.sources), envelopeBytes=Path(output).stat().st_size)


NODE_INTEROP = r"""
import {webcrypto, createHash} from 'node:crypto';
import {pathToFileURL} from 'node:url';
try {
  const parts=[]; for await (const chunk of process.stdin) parts.push(chunk);
  const input=JSON.parse(Buffer.concat(parts).toString('utf8'));
  const decode=s=>new Uint8Array(Buffer.from(s,'base64url'));
  const utf8=s=>new TextEncoder().encode(s);
  const digest=bytes=>createHash('sha256').update(bytes).digest('hex');
  let core=null;
  if (input.coreModule) core=await import(pathToFileURL(input.coreModule).href);
  let catalogue;
  if (core) catalogue=await core.decryptCatalogue(input.password,input.envelope);
  else {
    const e=input.envelope;
    const material=await webcrypto.subtle.importKey('raw',utf8(input.password),'PBKDF2',false,['deriveKey']);
    const key=await webcrypto.subtle.deriveKey({name:'PBKDF2',hash:'SHA-256',salt:decode(e.kdf.salt),iterations:e.kdf.iterations},material,{name:'AES-GCM',length:256},false,['decrypt']);
    const bytes=await webcrypto.subtle.decrypt({name:'AES-GCM',iv:decode(e.nonce),additionalData:utf8('jiumeng-vault-v1:catalog'),tagLength:128},key,decode(e.data));
    catalogue=JSON.parse(new TextDecoder().decode(bytes));
  }
  if(catalogue.format!=='jiumeng-vault-v1'||catalogue.count!==input.cases.length) throw Error('catalogue');
  let count=0;
  for (const c of input.cases) {
    const d=catalogue.files[c.id];
    if(!d) throw Error('file');
    const chunkMap=new Map(c.chunks.map(v=>[v.index,v]));
    const reader=core ? core.createVaultFileReader(d,{loadChunk:async(_d,index)=>{
      const chunk=chunkMap.get(index); if(!chunk)throw Error('unexpected chunk');
      return new Uint8Array(Buffer.from(chunk.ciphertext,'base64'));
    }}) : null;
    try {
      for (const cpart of c.chunks) {
        let plaintext;
        const begin=cpart.index*d.chunkSize,end=Math.min(d.bytes,begin+d.chunkSize);
        if(reader) plaintext=await reader.readRange(begin,end);
        else {
          const iv=new Uint8Array(12);iv.set(decode(d.noncePrefix));new DataView(iv.buffer).setUint32(8,cpart.index,false);
          const key=await webcrypto.subtle.importKey('raw',decode(d.key),'AES-GCM',false,['decrypt']);
          const aad=utf8(`jiumeng-vault-v1|${d.fileId}|${cpart.index}|${d.bytes}|${end-begin}`);
          plaintext=new Uint8Array(await webcrypto.subtle.decrypt({name:'AES-GCM',iv,additionalData:aad,tagLength:128},key,Buffer.from(cpart.ciphertext,'base64')));
        }
        if(plaintext.byteLength!==end-begin||digest(plaintext)!==cpart.expectedSha256)throw Error('byte mismatch');
        count++;
      }
    } finally { if(reader)reader.dispose(); }
  }
  process.stdout.write(JSON.stringify({ok:true,files:input.cases.length,chunks:count,core:core?'vault-crypto.mjs':'Node WebCrypto'}));
} catch {
  process.stdout.write(JSON.stringify({ok:false,error:'interop_failed'}));
  process.exitCode=1;
}
"""


def node_interop(password: str, catalogue: dict, cases: list[dict], *, core_module: Path | None = None) -> dict:
    """Keys and password travel only in a local pipe; child output is filtered."""
    request = {"password": password, "envelope": envelope(catalogue, password, CATALOG_AAD), "cases": cases,
               "coreModule": str(core_module.resolve()) if core_module else None}
    try:
        process = subprocess.run(["node", "--input-type=module", "-e", NODE_INTEROP], input=canonical(request),
                                 stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=90, check=False)
    except (OSError, subprocess.TimeoutExpired):
        raise VaultError("node_interop_unavailable") from None
    try:
        result = json.loads(process.stdout)
    except (ValueError, UnicodeError):
        raise VaultError("node_interop_failed") from None
    if process.returncode or not isinstance(result, dict) or result.get("ok") is not True or set(result) != {"ok", "files", "chunks", "core"}:
        raise VaultError("node_interop_failed")
    if result["files"] != len(cases) or result["chunks"] != sum(len(case["chunks"]) for case in cases) or result["core"] not in {"vault-crypto.mjs", "Node WebCrypto"}:
        raise VaultError("node_interop_result_mismatch")
    return result


def check_interoperability(migrator: Migrator, password: str, *, ids=None, limit=None, core_module=None) -> dict:
    """Read-only real-asset sample: at most four chunks, no plaintext artifact."""
    selected = [source for source in migrator.sources if (not ids or source.bv in ids) and migrator.file_done(source)]
    selected = selected[:limit if limit is not None else (len(ids) if ids else 1)]
    if not selected:
        raise VaultError("interop_requires_a_verified_file")
    cases, descriptors, sampled_chunks = [], {}, 0
    for source in selected:
        state = migrator.checkpoint.file(source)
        chunks = []
        for index in sorted({0, source.chunk_count - 1}):
            if sampled_chunks >= 4:
                raise VaultError("interop_sample_exceeds_four_chunk_bound")
            chunk = state["chunks"][index]
            source_wrapper = Source(source.bv, chunk["wrapperBytes"], chunk["wrapperSha256"], chunk["assetId"], chunk["assetName"], 0, 0)
            with migrator.client.source_response(source_wrapper) as response:
                wrapper = response.read(chunk["wrapperBytes"] + 1)
            if len(wrapper) != chunk["wrapperBytes"] or hashlib.sha256(wrapper).hexdigest() != chunk["wrapperSha256"]:
                raise VaultError("interop_wrapper_digest_size_mismatch")
            prefix = f'window.__jiumengChunk("{state["fileId"]}",{index},"'.encode("ascii")
            if not wrapper.startswith(prefix) or not wrapper.endswith(b'");\n'):
                raise VaultError("interop_wrapper_format_mismatch")
            try:
                cipher = base64.b64decode(wrapper[len(prefix):-4], validate=True)
            except ValueError:
                raise VaultError("interop_wrapper_base64_invalid") from None
            expected = min(CHUNK_SIZE, source.bytes - index * CHUNK_SIZE)
            if len(cipher) != expected + 16:
                raise VaultError("interop_cipher_size_mismatch")
            try:
                plain = AESGCM(unb64u(state["key"], 32)).decrypt(chunk_iv(unb64u(state["noncePrefix"], 8), index), cipher,
                                                                       chunk_aad(state["fileId"], index, source.bytes, expected))
            except InvalidTag:
                raise VaultError("interop_python_decryption_failed") from None
            digest = hashlib.sha256(plain).hexdigest()
            if source.chunk_count == 1 and (len(plain) != source.bytes or digest != source.sha256):
                raise VaultError("interop_original_pdf_digest_mismatch")
            chunks.append({"index": index, "ciphertext": base64.b64encode(cipher).decode("ascii"), "expectedSha256": digest})
            sampled_chunks += 1
        cases.append({"id": source.bv, "chunks": chunks})
        descriptors[source.bv] = public_descriptor(state)
    catalogue = {"format": FORMAT, "html": "<p>Local interoperability validation only.</p>", "updatedAt": now(),
                 "count": len(cases), "totalBytes": sum(descriptor["bytes"] for descriptor in descriptors.values()), "files": descriptors}
    result = node_interop(password, catalogue, cases, core_module=core_module)
    emit("interop_verified", **result)
    return result


@contextlib.contextmanager
def exclusive_checkpoint(path: Path):
    lock_path = Path(str(path) + ".lock")
    lock_path.parent.mkdir(parents=True, exist_ok=True)
    descriptor = os.open(lock_path, os.O_CREAT | os.O_RDWR, 0o600)
    try:
        try:
            fcntl.flock(descriptor, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            raise VaultError("checkpoint_already_in_use") from None
        yield
    finally:
        os.close(descriptor)


def parser() -> argparse.ArgumentParser:
    result = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    result.add_argument("mode", choices=("migrate", "verify", "interop"))
    for flag in ("manifest", "receipts", "checkpoint", "report"):
        result.add_argument("--" + flag, type=Path, required=True)
    result.add_argument("--work-dir", type=Path)
    result.add_argument("--reader-html", type=Path)
    result.add_argument("--catalog-out", type=Path)
    result.add_argument("--workers", type=int, choices=(1, 2, 3, 4), default=2)
    result.add_argument("--transport", choices=("urllib", "httpx"), default="urllib", help="Optional per-thread keep-alive pools; same proxy/CA, host and redirect policy.")
    result.add_argument("--core-module", type=Path, help="For interop: the actual browser vault-crypto.mjs; otherwise independent Node WebCrypto is used.")
    selected = result.add_mutually_exclusive_group()
    selected.add_argument("--ids", nargs="+", help="Only these BV IDs; global chunk placement is unchanged.")
    selected.add_argument("--limit", type=int, help="First N incomplete files in the fixed manifest order.")
    result.add_argument("--retries", type=int, default=6)
    result.add_argument("--max-rate-wait", type=int, default=3600, help="Maximum single advised wait; longer waits stop safely for a later resume.")
    return result


def main(argv=None) -> int:
    arguments = parser().parse_args(argv)
    stop = threading.Event()
    for signum in (signal.SIGINT, signal.SIGTERM):
        signal.signal(signum, lambda *_: stop.set())
    migrator = None
    client = None
    try:
        if arguments.limit is not None and arguments.limit < 1:
            raise VaultError("invalid_limit")
        if not 0 <= arguments.retries <= 12 or not 0 <= arguments.max_rate_wait <= 24 * 3600:
            raise VaultError("invalid_retry_policy")
        if bool(arguments.reader_html) != bool(arguments.catalog_out):
            raise VaultError("reader_html_and_catalogue_output_must_be_paired")
        paths = [arguments.checkpoint, arguments.report] + ([arguments.catalog_out] if arguments.catalog_out else [])
        if len({path.resolve() for path in paths}) != len(paths):
            raise VaultError("output_paths_must_differ")
        if sys.stdin.isatty():
            raise VaultError("hidden_stdin_json_required")
        raw = sys.stdin.buffer.read(64 * 1024 + 1)
        if len(raw) > 64 * 1024:
            raise VaultError("stdin_configuration_too_large")
        try:
            config = json.loads(raw)
        except (ValueError, UnicodeError):
            raise VaultError("invalid_stdin_configuration") from None
        del raw
        if not isinstance(config, dict) or set(config) != {"password", "releases"}:
            raise VaultError("invalid_stdin_configuration")
        password = config.pop("password")
        if not isinstance(password, str) or not password or len(password.encode("utf-8")) > 8192:
            raise VaultError("invalid_password_input")
        releases = release_configuration(config["releases"])
        del config
        sources = load_sources(arguments.manifest, arguments.receipts)
        ids = set(arguments.ids or [])
        if ids and not ids.issubset({source.bv for source in sources}):
            raise VaultError("unknown_selected_source")
        with exclusive_checkpoint(arguments.checkpoint):
            checkpoint = Checkpoint(arguments.checkpoint, password, sources, releases, create=arguments.mode == "migrate")
            client = GitHub.authenticated(stop, retries=arguments.retries, max_rate_wait=arguments.max_rate_wait, transport=arguments.transport)
            # Every mode makes authenticated reads; a prior cooldown applies
            # before even the first release/asset listing on resume.
            client.bind_upload_checkpoint(checkpoint)
            work_dir = arguments.work_dir or arguments.checkpoint.parent / "vault-tmp"
            migrator = Migrator(client, checkpoint, sources, releases, work_dir, arguments.report, stop)
            migrator.refresh_remote()
            migrator.audit("starting")
            if arguments.mode == "interop":
                result = check_interoperability(migrator, password, ids=ids, limit=arguments.limit, core_module=arguments.core_module)
                summary = migrator.audit("interop_verified")
                summary["interop"] = result
                atomic_json(arguments.report, summary)
                return 0
            if arguments.mode == "migrate":
                migrator.migrate(workers=arguments.workers, ids=ids, limit=arguments.limit)
            complete = migrator.verify_all()
            if complete and arguments.catalog_out:
                migrator.write_catalogue(password, arguments.reader_html, arguments.catalog_out)
            if not complete and arguments.catalog_out:
                emit("catalogue_not_written", reason="all_files_and_chunks_must_verify")
            return 0 if complete or arguments.mode == "migrate" else 2
    except VaultError as error:
        if migrator is not None:
            with contextlib.suppress(Exception):
                migrator.audit("failed", errors=1)
        emit("failed", code=error.code)
        return 1
    except Exception as error:
        # Never echo an arbitrary exception value: it might contain an HTTP
        # request, input configuration, signed source URL, or decrypted data.
        emit("failed", code="unexpected_failure", errorType=type(error).__name__)
        return 1
    finally:
        if client is not None:
            with contextlib.suppress(Exception):
                client.close()


if __name__ == "__main__":
    raise SystemExit(main())
