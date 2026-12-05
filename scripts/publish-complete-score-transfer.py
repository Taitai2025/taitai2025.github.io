#!/usr/bin/env python3
"""Validate a complete four-asset encrypted score edition and publish their exact bytes.

This reads data-only Base64 files committed through GitHub's file editor. It never
executes code from the transfer branch and never receives a PDF opening password.
Publication is opt-in; the default command only validates and reconstructs files.
"""
from argparse import ArgumentParser
import base64
from hashlib import sha256
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import struct
import tempfile
from zipfile import ZipFile

import fitz

REPOSITORY = 'Taitai2025/taitai2025.github.io'
TAG = re.compile(r'minyue-jianpu-gb2025-[a-z]+(?:-[a-z]+)*-\d{8}-v[1-9]\d*')
HASH = re.compile(r'[0-9a-f]{64}')
MIB = 1024 * 1024


def require(value, message):
    if not value:
        raise ValueError(message)


def safe_path(root, name):
    require(isinstance(name, str) and '\\' not in name, 'Invalid transfer path')
    p = PurePosixPath(name)
    require(not p.is_absolute() and all(s not in ('', '.', '..') for s in name.split('/')),
            'Unsafe transfer path')
    result = root.joinpath(*p.parts)
    require(result.resolve().is_relative_to(root.resolve()) and not result.is_symlink(),
            'Transfer path escapes its directory')
    return result


def pdf_check(data, pages, name):
    require(type(pages) is int and pages > 0, 'Missing PDF page count')
    with fitz.open(stream=data, filetype='pdf') as doc:
        require(doc.is_pdf and doc.needs_pass and doc.is_encrypted, 'Unprotected PDF: ' + name)
        require(doc.page_count == pages, 'PDF page count differs: ' + name)
        require(doc.authenticate('') == 0, 'Empty password opens PDF: ' + name)
        typ, enc = doc.xref_get_key(-1, 'Encrypt')
        if typ == 'xref':
            enc = doc.xref_object(int(enc.split()[0]))
        require(re.search(r'/V\s+5\b', enc) and re.search(r'/R\s+6\b', enc)
                and '/AESV3' in enc, 'Expected AES-256 revision 6 PDF: ' + name)


def encrypted_archive_check(path, manifest):
    """Inspect every member without possessing or accepting the opening password."""
    count = manifest.get('complete_member_count')
    require(type(count) is int and 1 <= count <= 5000, 'Invalid complete package member count')
    with ZipFile(path) as z:
        infos = z.infolist()
        require(len(infos) == count and len({i.filename for i in infos}) == count,
                'Complete package members differ')
        require(sum(i.file_size for i in infos) <= 900 * MIB, 'Complete expanded size exceeds limit')
        for info in infos:
            name = info.filename
            require(not info.is_dir() and not PurePosixPath(name).is_absolute()
                    and '\\' not in name and all(p not in ('', '.', '..') for p in name.split('/')),
                    'Unsafe complete-package member')
            require(info.flag_bits & 1 and info.compress_type == 99,
                    'Complete package contains an unencrypted member')
            require((info.external_attr >> 16) & 0o170000 != 0o120000, 'Archive symlink is disallowed')
            extra = info.extra
            aes = []
            offset = 0
            while offset + 4 <= len(extra):
                kind, size = struct.unpack_from('<HH', extra, offset)
                offset += 4
                require(offset + size <= len(extra), 'Truncated ZIP extra field')
                if kind == 0x9901:
                    aes.append(extra[offset:offset + size])
                offset += size
            require(offset == len(extra) and len(aes) == 1 and len(aes[0]) == 7,
                    'Missing WinZip AES member metadata')
            version, vendor, strength, compression = struct.unpack('<H2sBH', aes[0])
            require(version in (1, 2) and vendor == b'AE' and strength == 3 and compression in (0, 8),
                    'Expected AES-256 complete-package member')


def reconstruct(manifest_path, output):
    require(manifest_path.stat().st_size < MIB, 'Manifest is too large')
    m = json.loads(manifest_path.read_text(encoding='utf-8'))
    require(m.get('format') == 2 and m.get('repository') == REPOSITORY, 'Wrong manifest identity')
    require(TAG.fullmatch(m.get('tag', '')), 'Invalid reviewed-score release tag')
    require(re.fullmatch(r'[a-z0-9]+(?:-[a-z0-9]+)*', m.get('slug', '')), 'Invalid score slug')
    require(isinstance(m.get('title'), str) and 1 <= len(m['title']) <= 200, 'Invalid release title')
    require(isinstance(m.get('body'), str) and len(m['body'].encode()) < 20000, 'Invalid release notes')
    require('Score-' not in json.dumps(m, ensure_ascii=False), 'Opening password must remain private')
    require(m.get('independent_content_required_changes') == 0
            and m.get('independent_layout_required_changes') == 0, 'Reviews are not closed')
    for key in ('candidate_freeze_sha256', 'content_review_sha256', 'layout_review_sha256'):
        require(HASH.fullmatch(m.get(key, '')), 'Missing accepted identity: ' + key)
    assets = m.get('assets', [])
    expected = {m['slug'] + suffix for suffix in ('-combined.pdf', '-parts-01.zip', '-staff-full-score.pdf', '-complete-protected.zip')}
    require(len(assets) == 4 and {a.get('name') for a in assets} == expected, 'Unexpected public assets')
    require(sum(a['bytes'] for a in assets) < 450 * MIB, 'Transfer exceeds size budget')
    output.mkdir(parents=True, exist_ok=True)
    paths = []
    for a in assets:
        require(type(a['bytes']) is int and 0 < a['bytes'] <= 250 * MIB
                and HASH.fullmatch(a['sha256']), 'Invalid asset identity')
        chunks = a['chunks']
        require(isinstance(chunks, list) and 0 < len(chunks) <= 400, 'Invalid chunk count')
        target = output / a['name']
        require(not target.exists(), 'Output already exists; do not overwrite')
        total = 0
        digest = sha256()
        with target.open('xb') as f:
            for c in chunks:
                require(c['path'].endswith('.b64') and HASH.fullmatch(c['sha256']), 'Invalid chunk')
                p = safe_path(manifest_path.parent, c['path'])
                require(p.stat().st_size == c['bytes'] and c['bytes'] <= 8 * MIB, 'Chunk size differs')
                raw = p.read_bytes()
                require(sha256(raw).hexdigest() == c['sha256'], 'Chunk digest differs')
                payload = base64.b64decode(b''.join(raw.split()), validate=True)
                total += len(payload)
                require(total <= a['bytes'], 'Decoded asset exceeds declared size')
                digest.update(payload)
                f.write(payload)
        require(total == a['bytes'] and digest.hexdigest() == a['sha256'], 'Asset digest differs')
        if a['name'].endswith('.pdf'):
            pdf_check(target.read_bytes(), a['pages'], a['name'])
        elif a['name'].endswith('-complete-protected.zip'):
            encrypted_archive_check(target, m)
        else:
            parts = m['parts']
            require(len(parts) == m['part_count'] and len(parts) <= 1000, 'Wrong part count')
            lookup = {p['filename']: p for p in parts}
            require(len(lookup) == len(parts), 'Duplicate expected part name')
            with ZipFile(target) as z:
                infos = z.infolist()
                require(len(infos) == len(parts) and {i.filename for i in infos} == set(lookup),
                        'ZIP part names differ')
                require(sum(i.file_size for i in infos) <= 400 * MIB, 'ZIP expanded size exceeds limit')
                for info in infos:
                    name = info.filename
                    require('/' not in name and '\\' not in name and name.endswith('.pdf'), 'Unsafe ZIP member')
                    record = lookup[name]
                    require(info.file_size == record['bytes'] and HASH.fullmatch(record['sha256']),
                            'ZIP part size differs')
                    data = z.read(info)
                    require(sha256(data).hexdigest() == record['sha256'], 'ZIP part digest differs')
                    pdf_check(data, record['pages'], name)
        paths.append(target)
    return m, paths


def gh(*args, allow_failure=False):
    p = subprocess.run(['gh', *args], capture_output=True, text=True)
    require(allow_failure or p.returncode == 0, 'GitHub operation failed: ' + args[0])
    return p


def release_for_tag(tag):
    # The release-by-tag endpoint can return 404 for an existing draft. The
    # authenticated release list includes drafts, including those on later pages.
    query = gh('api', f'repos/{REPOSITORY}/releases?per_page=100',
               '--paginate', '--jq', '.[] | @json')
    releases = [json.loads(line) for line in query.stdout.splitlines() if line.strip()]
    require(all(isinstance(release, dict) for release in releases),
            'Cannot verify the authenticated release list')
    matches = [release for release in releases if release['tag_name'] == tag]
    require(len(matches) <= 1, 'Multiple releases have the requested tag')
    return matches[0] if matches else None


def publish(m, paths):
    require(os.environ.get('GITHUB_REPOSITORY') == REPOSITORY
            and os.environ.get('GITHUB_REF') == 'refs/heads/main'
            and os.environ.get('GITHUB_EVENT_NAME') == 'workflow_dispatch',
            'Publication is restricted to a manually dispatched main-branch workflow')
    release = release_for_tag(m['tag'])
    if release is None:
        with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', suffix='.md') as notes:
            notes.write(m['body']); notes.flush()
            gh('release', 'create', m['tag'], '--repo', REPOSITORY, '--draft', '--latest=false',
               '--target', os.environ['GITHUB_SHA'], '--title', m['title'], '--notes-file', notes.name)
        release = release_for_tag(m['tag'])
        require(release is not None, 'Cannot verify the newly created draft')
    require(release['draft'] is True, 'Refusing to modify an already public release')
    require(release['name'] == m['title'] and release['body'].strip() == m['body'].strip(),
            'Existing draft description differs')
    existing = {a['name']: a for a in release['assets']}
    expected = {a['name']: a for a in m['assets']}
    require(set(existing) <= set(expected), 'Draft contains unexpected assets')
    for path in paths:
        if path.name not in existing:
            gh('release', 'upload', m['tag'], str(path), '--repo', REPOSITORY)
    # Read back every public asset, rather than trusting an upload status alone.
    with tempfile.TemporaryDirectory(prefix='score-release-readback-') as temp:
        gh('release', 'download', m['tag'], '--repo', REPOSITORY, '--dir', temp)
        received = sorted(Path(temp).iterdir())
        require({p.name for p in received} == set(expected), 'Uploaded asset list differs')
        for p in received:
            a = expected[p.name]
            require(p.stat().st_size == a['bytes'] and sha256(p.read_bytes()).hexdigest() == a['sha256'],
                    'Uploaded asset readback differs')
    gh('release', 'edit', m['tag'], '--repo', REPOSITORY, '--draft=false', '--latest=false')
    public = json.loads(gh('api', f'repos/{REPOSITORY}/releases/tags/{m["tag"]}').stdout)
    require(public['draft'] is False and {a['name'] for a in public['assets']} == set(expected),
            'Final publication state differs')
    return public['html_url']


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument('--manifest', type=Path, required=True)
    p.add_argument('--output', type=Path, required=True)
    p.add_argument('--publish', action='store_true')
    a = p.parse_args()
    m, paths = reconstruct(a.manifest, a.output)
    result = {'status': 'validated', 'tag': m['tag'], 'parts': m['part_count'],
              'assets': [{k: x[k] for k in ('name', 'bytes', 'sha256')} for x in m['assets']]}
    if a.publish:
        result.update(status='published_and_exact_readback_verified', url=publish(m, paths))
    print(json.dumps(result, ensure_ascii=False, indent=2))


if __name__ == '__main__':
    main()
