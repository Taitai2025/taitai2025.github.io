#!/usr/bin/env python3
"""Validate and publish one frozen Dachao edition on its exact push branch."""
from __future__ import annotations
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

REPOSITORY = "Taitai2025/taitai2025.github.io"
ASSET_NAMES = {"dachao-combined.pdf", "dachao-parts-01.zip",
               "dachao-staff-full-score.pdf", "dachao-complete-protected.zip"}
TAG = re.compile(r"minyue-jianpu-gb2025-dachao-\d{8}-v[1-9]\d*\Z")
HASH = re.compile(r"[0-9a-f]{64}\Z")
OID = re.compile(r"[0-9a-f]{40}\Z")
LOCK_FIELDS = {"format", "repository", "slug", "tag", "publish_branch", "target_commit", "part_count",
               "manifest_sha256", "candidate_freeze_sha256", "content_review_sha256",
               "layout_review_sha256", "validator_sha256", "publisher_sha256", "direct_parts_sha256"}


def require(value, message):
    if not value:
        raise ValueError(message)


def sha(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON field")
        result[key] = value
    return result


def read_json(path):
    path = Path(path)
    require(path.is_file() and not path.is_symlink() and path.stat().st_size < 1024 * 1024,
            "Unsafe or oversized JSON input")
    return json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique_object)


def verify_lock(lock):
    require(set(lock) == LOCK_FIELDS and lock["format"] == 1 and lock["repository"] == REPOSITORY
            and lock["slug"] == "dachao" and lock["part_count"] == 120, "Wrong Dachao lock scope")
    require(TAG.fullmatch(lock["tag"]) and OID.fullmatch(lock["target_commit"]), "Wrong target/tag")
    for key in LOCK_FIELDS:
        if key.endswith("_sha256"):
            require(HASH.fullmatch(lock[key]), "Missing frozen SHA-256")
    require(lock["publish_branch"] == "score-publish-dachao-" + lock["candidate_freeze_sha256"][:12]
            + "-" + lock["manifest_sha256"][:8], "Wrong dedicated branch")


def verify_push(lock, environment):
    require(environment.get("GITHUB_REPOSITORY") == REPOSITORY
            and environment.get("GITHUB_EVENT_NAME") == "push"
            and environment.get("GITHUB_REF") == "refs/heads/" + lock["publish_branch"]
            and OID.fullmatch(environment.get("GITHUB_SHA", "")), "Wrong actual runner context")
    event = read_json(environment.get("GITHUB_EVENT_PATH", ""))
    require(event.get("ref") == environment["GITHUB_REF"] and event.get("after") == environment["GITHUB_SHA"]
            and event.get("deleted") is False and event.get("repository", {}).get("full_name") == REPOSITORY,
            "Push event differs from runner context")
    return environment["GITHUB_SHA"]


def module(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    result = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result


def load_bundle(lock_path, expected_sha, output):
    lock_path = Path(lock_path)
    require(HASH.fullmatch(expected_sha) and sha(lock_path) == expected_sha, "Lock changed after review")
    lock = read_json(lock_path)
    verify_lock(lock)
    root = lock_path.parent
    names = {"manifest.json": "manifest_sha256", "validator.py": "validator_sha256",
             "publish_dachao_frozen.py": "publisher_sha256",
             "publish_dachao_direct_parts.py": "direct_parts_sha256"}
    for name, key in names.items():
        path = root / name
        require(path.is_file() and not path.is_symlink() and sha(path) == lock[key], "Locked input changed")
    require(sha(__file__) == lock["publisher_sha256"], "Executing publisher differs")
    manifest = read_json(root / "manifest.json")
    require(manifest.get("format") == 2 and manifest.get("repository") == REPOSITORY
            and manifest.get("slug") == "dachao" and manifest.get("tag") == lock["tag"]
            and manifest.get("part_count") == 120, "Manifest scope differs")
    for key in ("candidate_freeze_sha256", "content_review_sha256", "layout_review_sha256"):
        require(manifest.get(key) == lock[key], "Acceptance identity differs")
    require(manifest.get("independent_content_required_changes") == 0
            and manifest.get("independent_layout_required_changes") == 0, "Independent corrections remain")
    require(len(manifest["assets"]) == 4 and {a["name"] for a in manifest["assets"]} == ASSET_NAMES,
            "Wrong four-asset set")
    validator = module(root / "validator.py", "dachao_validator")
    checked, paths = validator.reconstruct(root / "manifest.json", Path(output))
    require(checked == manifest, "Validator changed the manifest")
    direct = module(root / "publish_dachao_direct_parts.py", "dachao_direct_parts")
    plan = direct.build_plan(manifest, Path(output) / "dachao-parts-01.zip", validator.pdf_check)
    return lock, manifest, paths, direct, plan


class GitHub:
    def call(self, arguments, allow_missing=False):
        process = subprocess.run(["gh", *map(str, arguments)], capture_output=True, text=True)
        if process.returncode:
            if allow_missing and "HTTP 404" in process.stderr:
                return None
            raise RuntimeError("GitHub operation failed: " + str(arguments[0])
                               + " (exit " + str(process.returncode) + ")")
        return process.stdout

    def json(self, arguments, allow_missing=False):
        result = self.call(arguments, allow_missing)
        return None if result is None else json.loads(result)

    def release(self, tag):
        output = self.call(["api", f"repos/{REPOSITORY}/releases?per_page=100", "--paginate", "--jq", ".[] | @json"])
        matches = [r for r in (json.loads(line) for line in output.splitlines() if line.strip()) if r["tag_name"] == tag]
        require(len(matches) <= 1, "Duplicate release tag")
        return matches[0] if matches else None

    def tag_target(self, tag):
        row = self.json(["api", f"repos/{REPOSITORY}/git/ref/tags/{tag}"], allow_missing=True)
        if row is None:
            return None
        obj = row["object"]
        for _ in range(4):
            if obj["type"] == "commit":
                require(OID.fullmatch(obj["sha"]), "Wrong tag target")
                return obj["sha"]
            require(obj["type"] == "tag" and OID.fullmatch(obj["sha"]), "Wrong tag object")
            obj = self.json(["api", f"repos/{REPOSITORY}/git/tags/{obj['sha']}"])["object"]
        raise ValueError("Tag indirection exceeds budget")

    def create_draft(self, lock, manifest):
        with tempfile.NamedTemporaryFile(mode="w", encoding="utf-8", suffix=".md") as body:
            body.write(manifest["body"])
            body.flush()
            self.call(["release", "create", lock["tag"], "--repo", REPOSITORY, "--draft", "--latest=false",
                       "--target", lock["target_commit"], "--title", manifest["title"], "--notes-file", body.name])

    def upload(self, tag, path):
        self.call(["release", "upload", tag, str(path), "--repo", REPOSITORY])

    def download(self, tag, name, destination):
        self.call(["release", "download", tag, "--repo", REPOSITORY, "--pattern", name, "--dir", str(destination)])

    def make_public(self, tag):
        self.call(["release", "edit", tag, "--repo", REPOSITORY, "--draft=false", "--latest=false"])


def release_identity(release, lock, manifest):
    require(release is not None and release["tag_name"] == lock["tag"]
            and release["name"] == manifest["title"] and (release["body"] or "").strip() == manifest["body"].strip()
            and release["target_commitish"] == lock["target_commit"] and type(release["draft"]) is bool,
            "Existing release identity differs")
    rows = release["assets"]
    current = {r["name"]: r for r in rows}
    require(len(current) == len(rows) and set(current) <= ASSET_NAMES, "Unexpected release assets")
    expected = {r["name"]: r for r in manifest["assets"]}
    for name, row in current.items():
        require(row["state"] == "uploaded" and row["size"] == expected[name]["bytes"]
                and (not row.get("digest") or row["digest"] == "sha256:" + expected[name]["sha256"]),
                "Existing release asset differs")
    return current


def readback(github, tag, names, expected):
    checked = []
    with tempfile.TemporaryDirectory(prefix="dachao-release-readback-") as temp:
        for name in sorted(names):
            directory = Path(temp) / name
            directory.mkdir()
            github.download(tag, name, directory)
            path = directory / name
            require(list(directory.iterdir()) == [path] and path.is_file() and not path.is_symlink()
                    and path.stat().st_size == expected[name]["bytes"] and sha(path) == expected[name]["sha256"],
                    "Actual remote asset bytes differ")
            checked.append({key: expected[name][key] for key in ("name", "bytes", "sha256")})
    return checked


def direct_receipt_checked(receipt, manifest):
    archive = next(a for a in manifest["assets"] if a["name"] == "dachao-parts-01.zip")
    require(receipt.get("status") in ("DIRECT_PARTS_PUBLISHED_AND_READ_BACK", "DIRECT_PARTS_ALREADY_PRESENT_AND_READ_BACK")
            and receipt.get("part_count") == 120 and receipt.get("branch") == "score-pdf-files"
            and receipt.get("parts_zip_sha256") == archive["sha256"]
            and receipt.get("index_path") == "scores/data/direct-parts/dachao/" + manifest["tag"] + ".json"
            and OID.fullmatch(receipt.get("verified_head", ""))
            and HASH.fullmatch(receipt.get("index_sha256", "")), "Direct-part verification is incomplete")
    return receipt


def publish_verified(lock, manifest, paths, github, publish_parts):
    verify_lock(lock)
    require(manifest.get("repository") == REPOSITORY and manifest.get("slug") == "dachao"
            and manifest.get("tag") == lock["tag"] and manifest.get("part_count") == 120,
            "Publication manifest outside lock scope")
    for key in ("candidate_freeze_sha256", "content_review_sha256", "layout_review_sha256"):
        require(manifest.get(key) == lock[key], "Publication acceptance changed")
    expected = {r["name"]: r for r in manifest["assets"]}
    local = {Path(p).name: Path(p) for p in paths}
    require(len(manifest["assets"]) == 4 and len(paths) == 4 and set(local) == set(expected) == ASSET_NAMES,
            "Wrong publication asset set")
    for name, path in local.items():
        require(path.is_file() and not path.is_symlink() and path.stat().st_size == expected[name]["bytes"]
                and sha(path) == expected[name]["sha256"], "Local asset changed")
    target = github.tag_target(lock["tag"])
    require(target is None or target == lock["target_commit"], "Tag belongs to another commit")
    release = github.release(lock["tag"])
    if release is None:
        github.create_draft(lock, manifest)
        release = github.release(lock["tag"])
    current = release_identity(release, lock, manifest)
    if not release["draft"]:
        require(set(current) == ASSET_NAMES, "Public release incomplete; refusing asset edits")
        checked = readback(github, lock["tag"], current, expected)
        direct = direct_receipt_checked(publish_parts(), manifest)
        require(github.tag_target(lock["tag"]) == lock["target_commit"], "Public target differs")
        return {"status": "ALREADY_PUBLISHED_EXACT_BYTES_VERIFIED", "release_id": release["id"],
                "url": release["html_url"], "assets": checked, "direct_parts": direct}
    if current:
        readback(github, lock["tag"], current, expected)
    for name in sorted(ASSET_NAMES - set(current)):
        github.upload(lock["tag"], local[name])
    uploaded_release = github.release(lock["tag"])
    require(uploaded_release["id"] == release["id"] and uploaded_release["draft"] is True, "Draft changed")
    uploaded = release_identity(uploaded_release, lock, manifest)
    require(set(uploaded) == ASSET_NAMES, "Draft incomplete")
    checked = readback(github, lock["tag"], uploaded, expected)
    direct = direct_receipt_checked(publish_parts(), manifest)
    identities = {name: row["id"] for name, row in uploaded.items()}
    ready = github.release(lock["tag"])
    require(ready["id"] == release["id"] and ready["draft"] is True
            and {n: r["id"] for n, r in release_identity(ready, lock, manifest).items()} == identities,
            "Draft changed after all readback")
    github.make_public(lock["tag"])
    public = github.release(lock["tag"])
    require(public["id"] == release["id"] and public["draft"] is False
            and {n: r["id"] for n, r in release_identity(public, lock, manifest).items()} == identities
            and github.tag_target(lock["tag"]) == lock["target_commit"], "Final public identity differs")
    return {"status": "PUBLISHED_EXACT_REMOTE_BYTES_VERIFIED", "release_id": public["id"],
            "url": public["html_url"], "assets": checked, "direct_parts": direct}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lock", type=Path, required=True)
    parser.add_argument("--lock-sha256", required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--receipt", type=Path, required=True)
    parser.add_argument("--publish", action="store_true")
    args = parser.parse_args()
    require(not args.output.exists() and not args.receipt.exists(), "Preserve old outputs and receipts")
    lock, manifest, paths, direct, plan = load_bundle(args.lock, args.lock_sha256, args.output)
    result = {"repository": REPOSITORY, "slug": "dachao", "tag": lock["tag"],
              "candidate_freeze_sha256": lock["candidate_freeze_sha256"],
              "manifest_sha256": lock["manifest_sha256"], "lock_sha256": args.lock_sha256,
              "status": "VALIDATED_LOCALLY_NOT_PUBLISHED"}
    if args.publish:
        result["event_commit"] = verify_push(lock, os.environ)
        github = GitHub()
        def publish_parts():
            receipt = direct.publish_direct_parts(plan, direct.GitData(github))
            receipt["browser_delivery"] = direct.verify_browser_delivery(receipt, plan)
            return receipt
        result.update(publish_verified(lock, manifest, paths, github, publish_parts))
    args.receipt.parent.mkdir(parents=True, exist_ok=True)
    args.receipt.write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(result, ensure_ascii=False), flush=True)


if __name__ == "__main__":
    main()
