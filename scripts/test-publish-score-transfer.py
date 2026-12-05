"""Exercise accepted encrypted bytes and reject changed or unsafe complete packages."""
import base64
import copy
import hashlib
import importlib.util
import io
import json
from pathlib import Path
import tempfile
import unittest
import zipfile

import fitz

SCRIPT = Path(__file__).with_name("publish-score-transfer.py")
spec = importlib.util.spec_from_file_location("publisher", SCRIPT)
publisher = importlib.util.module_from_spec(spec)
spec.loader.exec_module(publisher)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def zip_bytes(members):
    out = io.BytesIO()
    with zipfile.ZipFile(out, "w", zipfile.ZIP_DEFLATED) as z:
        for name, data in members:
            z.writestr(name, data)
    return out.getvalue()


class ScoreTransferTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        with fitz.open() as doc:
            doc.new_page().insert_text((72, 72), "Score publishing validation fixture")
            self.plain = doc.tobytes()
            self.protected = doc.tobytes(encryption=fitz.PDF_ENCRYPT_AES_256,
                                         owner_pw="fixture-owner", user_pw="fixture-reader")
        self.part_name = "01_fixture_fixed.pdf"
        self.part_path = "独立分谱/带主旋律/固定调/" + self.part_name
        self.combined_path = "验证用_全部分谱合订本.pdf"
        self.notes = {
            "使用与校勘说明.md": b"# Public edition notes\n",
            "文件校验表.json": b"{}\n",
            "校勘与审查/独立内容审查.md": b"# Independent content review accepted\n",
            "校勘与审查/独立排版审查.md": b"# Independent layout review accepted\n",
            "校勘与审查/内容审查结论.json": b'{"status":"accepted_content"}\n',
            "校勘与审查/排版审查结论.json": b'{"status":"accepted"}\n',
        }
        self.members = [(self.part_path, self.protected), (self.combined_path, self.protected),
                        *self.notes.items()]

    def tearDown(self):
        self.tmp.cleanup()

    def make_manifest(self, format_number=3, members=None, top_pdf=None):
        members = self.members if members is None else members
        top_pdf = self.protected if top_pdf is None else top_pdf
        part = dict(filename=self.part_name, complete_path=self.part_path,
                    bytes=len(self.protected), sha256=sha(self.protected), pages=1)
        data = {
            "fixture-combined.pdf": top_pdf,
            "fixture-parts-01.zip": zip_bytes([(self.part_name, self.protected)]),
        }
        if format_number == 3:
            data["fixture-complete.zip"] = zip_bytes(members)
        assets = []
        for i, (name, content) in enumerate(data.items()):
            encoded = base64.b64encode(content) + b"\n"
            chunk = f"chunk-{i}.b64"
            (self.root / chunk).write_bytes(encoded)
            record = dict(name=name, bytes=len(content), sha256=sha(content),
                          chunks=[dict(path=chunk, bytes=len(encoded), sha256=sha(encoded))])
            if name.endswith(".pdf"):
                record["pages"] = 1
            assets.append(record)
        return dict(format=format_number, repository=publisher.REPOSITORY,
                    tag="minyue-jianpu-gb2025-fixture-20261205-v1", slug="fixture",
                    title="Fixture only", body="Local validator fixture; never publish.",
                    independent_content_required_changes=0, independent_layout_required_changes=0,
                    candidate_freeze_sha256="a" * 64,
                    content_review_sha256=sha(self.notes["校勘与审查/独立内容审查.md"]),
                    layout_review_sha256=sha(self.notes["校勘与审查/独立排版审查.md"]),
                    part_count=1, parts=[part], assets=assets, combined_member=self.combined_path,
                    complete_members=[dict(path=n, bytes=len(b), sha256=sha(b)) for n, b in members])

    def reconstruct(self, manifest):
        path = self.root / "manifest.json"
        path.write_text(json.dumps(manifest, ensure_ascii=False))
        return publisher.reconstruct(path, self.root / "out")

    def test_existing_two_asset_format_stays_valid(self):
        _, paths = self.reconstruct(self.make_manifest(1))
        self.assertEqual(len(paths), 2)

    def test_complete_package_reconstructs_exact_protected_bytes(self):
        manifest = self.make_manifest()
        _, paths = self.reconstruct(manifest)
        self.assertEqual(len(paths), 3)
        for path in paths:
            expected = next(a for a in manifest["assets"] if a["name"] == path.name)
            self.assertEqual(sha(path.read_bytes()), expected["sha256"])

    def test_unprotected_top_pdf_is_rejected(self):
        with self.assertRaisesRegex(ValueError, "Unprotected PDF"):
            self.reconstruct(self.make_manifest(top_pdf=self.plain))

    def test_changed_pdf_inside_complete_package_is_rejected(self):
        members = [(n, self.plain if n == self.part_path else b) for n, b in self.members]
        with self.assertRaisesRegex(ValueError, "Complete PDF differs"):
            self.reconstruct(self.make_manifest(members=members))

    def test_extra_source_file_is_rejected(self):
        with self.assertRaisesRegex(ValueError, "only the public review notes"):
            self.reconstruct(self.make_manifest(members=self.members + [("source.musicxml", b"<score/>")]))

    def test_duplicate_member_is_rejected(self):
        with self.assertRaisesRegex(ValueError, "Duplicate complete-package"):
            self.reconstruct(self.make_manifest(members=self.members + [self.members[0]]))

    def test_review_digest_must_match_accepted_report(self):
        manifest = self.make_manifest()
        manifest["content_review_sha256"] = "b" * 64
        with self.assertRaisesRegex(ValueError, "accepted review identities"):
            self.reconstruct(manifest)

    def test_private_opening_password_marker_is_rejected(self):
        members = [(n, b"private Score-do-not-publish" if n == "使用与校勘说明.md" else b)
                   for n, b in self.members]
        with self.assertRaisesRegex(ValueError, "Opening password must remain private"):
            self.reconstruct(self.make_manifest(members=members))

    def test_unclosed_reviews_are_rejected(self):
        manifest = self.make_manifest()
        manifest["independent_layout_required_changes"] = 1
        with self.assertRaisesRegex(ValueError, "Reviews are not closed"):
            self.reconstruct(manifest)

    def test_parent_traversal_in_complete_path_is_rejected(self):
        unsafe = "独立分谱/../" + self.part_name
        members = [(unsafe if n == self.part_path else n, b) for n, b in self.members]
        manifest = self.make_manifest(members=members)
        manifest["parts"][0]["complete_path"] = unsafe
        with self.assertRaisesRegex(ValueError, "Unsafe complete-package member"):
            self.reconstruct(manifest)


if __name__ == "__main__":
    unittest.main(verbosity=2)
