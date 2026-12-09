#!/usr/bin/env python3
"""Publish 120 protected Dachao PDFs and their immutable index without checkout."""
from __future__ import annotations
import base64
import hashlib
import json
from pathlib import Path
import re
import stat
import tempfile
from urllib.request import Request, urlopen
from zipfile import ZipFile

REPOSITORY = "Taitai2025/taitai2025.github.io"
BRANCH = "score-pdf-files"
COUNT = 120
TAG = re.compile(r"minyue-jianpu-gb2025-dachao-\d{8}-v[1-9]\d*\Z")
OID = re.compile(r"[0-9a-f]{40}\Z")
HASH = re.compile(r"[0-9a-f]{64}\Z")
MAX_PDF = 100 * 1024 * 1024


def require(value, message):
    if not value:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def blob_id(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def file_digest(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def build_plan(manifest, archive, pdf_check):
    require(manifest.get("repository") == REPOSITORY and manifest.get("slug") == "dachao"
            and TAG.fullmatch(manifest.get("tag", "")) and manifest.get("part_count") == COUNT,
            "Only the accepted Dachao edition may publish direct parts")
    assets = [a for a in manifest["assets"] if a["name"] == "dachao-parts-01.zip"]
    require(len(assets) == 1, "Missing unique frozen parts ZIP")
    asset, archive = assets[0], Path(archive)
    require(archive.is_file() and not archive.is_symlink()
            and archive.stat().st_size == asset["bytes"] and file_digest(archive) == asset["sha256"],
            "Frozen parts archive changed")
    parts = manifest["parts"]
    require(len(parts) == COUNT and len({p["filename"] for p in parts}) == COUNT,
            "Expected 120 unique accepted part records")
    edition = manifest["tag"] + "-" + asset["sha256"][:16]
    rows, files = {}, []
    with ZipFile(archive) as bundle:
        infos = bundle.infolist()
        require(len(infos) == COUNT and {i.filename for i in infos} == {p["filename"] for p in parts},
                "ZIP membership differs from accepted parts")
        require(sum(i.file_size for i in infos) <= 400 * 1024 * 1024, "Expanded ZIP exceeds budget")
        for number, part in enumerate(parts, 1):
            name = part["filename"]
            require(name.endswith(".pdf") and "/" not in name and "\\" not in name, "Unsafe PDF name")
            info = bundle.getinfo(name)
            require(not info.is_dir() and not info.flag_bits & 1
                    and not stat.S_ISLNK(info.external_attr >> 16)
                    and 0 < info.file_size <= MAX_PDF and info.file_size == part["bytes"],
                    "Invalid PDF member")
            data = bundle.read(info)
            require(HASH.fullmatch(part["sha256"]) and digest(data) == part["sha256"],
                    "Part SHA-256 differs")
            pdf_check(data, part["pages"], name)
            path = f"parts/dachao/{edition}/{number:04d}.pdf"
            rows[name] = {"path": path, "sha256": part["sha256"], "pages": part["pages"], "bytes": len(data)}
            files.append(dict(rows[name], filename=name, git_blob_sha1=blob_id(data)))
    index_path = "scores/data/direct-parts/dachao/" + manifest["tag"] + ".json"
    index_bytes = (json.dumps({"dachao": rows}, ensure_ascii=False, sort_keys=True,
                             separators=(",", ":")) + "\n").encode()
    files.append({"path": index_path, "bytes": len(index_bytes), "sha256": digest(index_bytes),
                  "git_blob_sha1": blob_id(index_bytes)})
    return {"tag": manifest["tag"], "edition": edition, "archive": str(archive),
            "archive_sha256": asset["sha256"], "files": files,
            "index_path": index_path, "index_bytes": index_bytes}


class RefConflict(RuntimeError):
    pass


class GitData:
    """Fixed repository Git Data, with GraphQL beforeOid for an atomic ref CAS."""
    def __init__(self, github):
        self.github, self.trees, self.repository_id = github, {}, None

    def request(self, endpoint, payload=None):
        require(endpoint == f"repos/{REPOSITORY}" or endpoint.startswith(f"repos/{REPOSITORY}/") or endpoint == "graphql",
                "Wrong repository endpoint")
        args = ["api", endpoint, "-H", "X-GitHub-Api-Version: 2022-11-28"]
        if payload is None:
            return self.github.json(args)
        with tempfile.NamedTemporaryFile(mode="w", encoding="utf-8", suffix=".json") as body:
            json.dump(payload, body, ensure_ascii=False, separators=(",", ":"))
            body.flush()
            return self.github.json([*args, "--method", "POST", "--input", body.name])

    def get(self, suffix, payload=None):
        require(suffix.startswith("git/"), "Only Git Data resource expected")
        return self.request(f"repos/{REPOSITORY}/{suffix}", payload)

    def head(self):
        row = self.get("git/ref/heads/" + BRANCH)
        require(row["ref"] == "refs/heads/" + BRANCH and row["object"]["type"] == "commit"
                and OID.fullmatch(row["object"]["sha"]), "Wrong asset branch")
        return row["object"]["sha"]

    def commit(self, oid):
        require(OID.fullmatch(oid), "Invalid commit SHA")
        row = self.get("git/commits/" + oid)
        require(row["sha"] == oid and OID.fullmatch(row["tree"]["sha"]), "Commit identity differs")
        return row

    def tree(self, oid):
        require(OID.fullmatch(oid), "Invalid tree SHA")
        if oid not in self.trees:
            row = self.get("git/trees/" + oid)
            require(row["sha"] == oid and row.get("truncated") is False, "Incomplete Git tree")
            entries = row["tree"]
            require(len(entries) == len({r["path"] for r in entries})
                    and all("/" not in r["path"] and r["path"] not in ("", ".", "..")
                            and OID.fullmatch(r["sha"]) for r in entries), "Unsafe Git tree")
            self.trees[oid] = {r["path"]: r for r in entries}
        return self.trees[oid]

    def blob(self, oid):
        require(OID.fullmatch(oid), "Invalid blob SHA")
        row = self.get("git/blobs/" + oid)
        require(row["sha"] == oid and row["encoding"] == "base64", "Unexpected blob encoding")
        data = base64.b64decode("".join(row["content"].split()), validate=True)
        require(len(data) == row["size"] and blob_id(data) == oid, "Remote blob identity differs")
        return data

    def create_blob(self, data):
        row = self.get("git/blobs", {"encoding": "base64", "content": base64.b64encode(data).decode()})
        require(row["sha"] == blob_id(data), "Created blob differs")
        return row["sha"]

    def create_tree(self, base, entries):
        row = self.get("git/trees", {"base_tree": base, "tree": entries})
        require(OID.fullmatch(row["sha"]), "Missing tree SHA")
        return row["sha"]

    def create_commit(self, parent, tree, tag):
        require(TAG.fullmatch(tag), "Wrong commit work")
        row = self.get("git/commits", {"message": "Publish protected Dachao parts: " + tag,
                                     "parents": [parent], "tree": tree})
        require(OID.fullmatch(row["sha"]) and row["tree"]["sha"] == tree
                and [r["sha"] for r in row["parents"]] == [parent], "Wrong commit ancestry")
        return row["sha"]

    def advance(self, expected, after):
        require(OID.fullmatch(expected) and OID.fullmatch(after), "Missing CAS identities")
        if self.head() != expected:
            raise RefConflict("Asset branch changed before update")
        if self.repository_id is None:
            row = self.request(f"repos/{REPOSITORY}")
            require(row["full_name"].lower() == REPOSITORY.lower(), "Wrong repository metadata")
            self.repository_id = row["node_id"]
        mutation = "mutation($input:UpdateRefsInput!){updateRefs(input:$input){clientMutationId}}"
        payload = {"query": mutation, "variables": {"input": {
            "repositoryId": self.repository_id,
            "clientMutationId": "dachao-" + after,
            "refUpdates": [{"name": "refs/heads/" + BRANCH, "beforeOid": expected,
                            "afterOid": after, "force": False}]}}}
        try:
            result = self.request("graphql", payload)
        except RuntimeError as exc:
            if self.head() != expected:
                raise RefConflict("Asset branch advanced during atomic CAS") from exc
            raise
        if result.get("errors"):
            if self.head() != expected:
                raise RefConflict("Asset branch advanced during atomic CAS")
            raise RuntimeError("Atomic asset-branch update was rejected")
        require(result["data"]["updateRefs"]["clientMutationId"] == "dachao-" + after,
                "Atomic update receipt differs")


def resolve(github, tree, path):
    pieces = path.split("/")
    require(all(p not in ("", ".", "..") and "\\" not in p for p in pieces), "Unsafe lookup")
    for number, piece in enumerate(pieces):
        row = github.tree(tree).get(piece)
        if row is None:
            return None
        if number == len(pieces) - 1:
            return row
        require(row["mode"] == "040000" and row["type"] == "tree", "Non-directory ancestor")
        tree = row["sha"]


def missing_files(github, tree, files):
    missing = []
    for record in files:
        row = resolve(github, tree, record["path"])
        if row is None:
            missing.append(record)
        else:
            require(row["mode"] == "100644" and row["type"] == "blob"
                    and row["sha"] == record["git_blob_sha1"],
                    "Immutable edition path collision: " + record["path"])
    return missing


def check_tree_delta(github, before, after, expected, prefix=""):
    if before == after:
        return
    old = {} if before is None else github.tree(before)
    new = github.tree(after)
    for name in old.keys() | new.keys():
        left, right = old.get(name), new.get(name)
        if left and right and all(left[k] == right[k] for k in ("sha", "type", "mode")):
            continue
        path = prefix + name
        require(right is not None, "Deleting existing assets is forbidden")
        if path in expected:
            require(left is None and right["mode"] == "100644" and right["type"] == "blob"
                    and right["sha"] == expected[path], "Unexpected edition leaf change")
        else:
            require(any(p.startswith(path + "/") for p in expected), "Changed unrelated path: " + path)
            require(right["mode"] == "040000" and right["type"] == "tree"
                    and (left is None or (left["mode"] == "040000" and left["type"] == "tree")),
                    "Unexpected directory replacement")
            check_tree_delta(github, left["sha"] if left else None, right["sha"], expected, path + "/")


def verify_all_blobs(github, revision, plan):
    tree = github.commit(revision)["tree"]["sha"]
    require(not missing_files(github, tree, plan["files"]), "Published edition incomplete")
    checked = set()
    for record in plan["files"]:
        if record["git_blob_sha1"] in checked:
            continue
        data = github.blob(record["git_blob_sha1"])
        require(len(data) == record["bytes"] and digest(data) == record["sha256"],
                "Published part or index differs from accepted SHA-256")
        checked.add(record["git_blob_sha1"])
    return len(checked)


def publish_direct_parts(plan, github, max_attempts=5):
    require(TAG.fullmatch(plan["tag"]) and len(plan["files"]) == COUNT + 1, "Wrong part plan")
    require(HASH.fullmatch(plan["archive_sha256"]) and
            plan["edition"] == plan["tag"] + "-" + plan["archive_sha256"][:16], "Wrong edition identity")
    expected = {r["path"]: r["git_blob_sha1"] for r in plan["files"]}
    index_path = "scores/data/direct-parts/dachao/" + plan["tag"] + ".json"
    pdf_paths = {f"parts/dachao/{plan['edition']}/{n:04d}.pdf" for n in range(1, COUNT + 1)}
    require(len(expected) == COUNT + 1 and plan["index_path"] == index_path
            and set(expected) == pdf_paths | {index_path}, "Publication path scope differs")
    require(file_digest(plan["archive"]) == plan["archive_sha256"], "Frozen ZIP changed")
    uploaded, updated = set(), None
    for attempt in range(1, max_attempts + 1):
        before = github.head()
        base_tree = github.commit(before)["tree"]["sha"]
        missing = missing_files(github, base_tree, plan["files"])
        if not missing:
            after = before
            break
        with ZipFile(plan["archive"]) as archive:
            for record in missing:
                if record["git_blob_sha1"] in uploaded:
                    continue
                data = plan["index_bytes"] if record["path"] == index_path else archive.read(record["filename"])
                require(len(data) == record["bytes"] and digest(data) == record["sha256"]
                        and blob_id(data) == record["git_blob_sha1"], "Planned bytes changed")
                require(github.create_blob(data) == record["git_blob_sha1"], "Created blob differs")
                uploaded.add(record["git_blob_sha1"])
        entries = [{"path": r["path"], "mode": "100644", "type": "blob", "sha": r["git_blob_sha1"]}
                   for r in missing]
        tree = github.create_tree(base_tree, entries)
        check_tree_delta(github, base_tree, tree, expected)
        after = github.create_commit(before, tree, plan["tag"])
        try:
            github.advance(before, after)
        except RefConflict:
            continue
        updated = after
        break
    else:
        raise RefConflict("Repeated concurrent updates; no forced update attempted")
    final_head = github.head()
    unique = verify_all_blobs(github, final_head, plan)
    return {"status": "DIRECT_PARTS_PUBLISHED_AND_READ_BACK" if updated else "DIRECT_PARTS_ALREADY_PRESENT_AND_READ_BACK",
            "branch": BRANCH, "commit": updated or after, "verified_head": final_head,
            "attempts": attempt, "part_count": COUNT, "verified_unique_blobs": unique,
            "index_path": index_path, "index_sha256": digest(plan["index_bytes"]),
            "parts_zip_sha256": plan["archive_sha256"], "edition": plan["edition"]}


def verify_browser_delivery(receipt, plan):
    results = []
    for number in (0, 59, 119):
        row = plan["files"][number]
        end = min(127, row["bytes"] - 1)
        url = f"https://raw.githubusercontent.com/{REPOSITORY}/{receipt['verified_head']}/{row['path']}"
        request = Request(url, headers={"Origin": "https://taitai2025.github.io",
                                        "Range": f"bytes=0-{end}", "User-Agent": "Dachao publication"})
        with urlopen(request, timeout=30) as response:
            require(response.status == 206 and response.headers.get("Access-Control-Allow-Origin")
                    in ("*", "https://taitai2025.github.io")
                    and response.headers.get("Content-Range") == f"bytes 0-{end}/{row['bytes']}"
                    and response.read(end + 2).startswith(b"%PDF-"), "Raw PDF CORS/Range failed")
        results.append({"path": row["path"], "cors_range": "verified"})
    return results
