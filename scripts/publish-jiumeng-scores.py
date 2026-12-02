#!/usr/bin/env python3
"""Publish verified Jiumeng PDFs from private staging manifests.

Private inventories, passwords, source PDFs, and receipts stay outside the repo.
Each asset is encrypted, checked without altering page streams, uploaded once,
and reconciled against GitHub's SHA-256 before temporary bytes are removed.
"""
import argparse
import concurrent.futures
import getpass
import hashlib
import json
import os
from pathlib import Path
import re
import secrets
import subprocess
import time
import urllib.error
import urllib.parse
import urllib.request

import fitz

REPOSITORY = 'Taitai2025/taitai2025.github.io'


def digest_file(path):
    h = hashlib.sha256()
    with open(path, 'rb') as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b''):
            h.update(chunk)
    return h.hexdigest()


def json_write(path, value):
    path = Path(path)
    temporary = path.with_suffix('.tmp')
    temporary.write_text(json.dumps(value, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')
    temporary.replace(path)


def stream_digests(document):
    return {i: hashlib.sha256(document.xref_stream_raw(i)).hexdigest()
            for i in range(1, document.xref_length()) if document.xref_is_stream(i)}


def api_json(url, token, file=None):
    headers = {'Authorization': 'Bearer ' + token, 'Accept': 'application/vnd.github+json',
               'X-GitHub-Api-Version': '2022-11-28', 'User-Agent': 'guoyue-score-publication'}
    if file:
        headers.update({'Content-Type': 'application/pdf', 'Content-Length': str(Path(file).stat().st_size)})
        with open(file, 'rb') as data:
            request = urllib.request.Request(url, data=data, method='POST', headers=headers)
            with urllib.request.urlopen(request, timeout=600) as reply:
                return json.load(reply)
    with urllib.request.urlopen(urllib.request.Request(url, headers=headers), timeout=90) as reply:
        return json.load(reply)


def publish_one(job):
    item, source, workspace, release_id, tag, password, token = job
    workspace = Path(workspace)
    bv = item['bv']
    receipt_path = workspace / 'published' / (bv + '.json')
    path = Path(source.get('local_path') or source['path'])
    source_hash = digest_file(path)
    if source_hash != source['sha256']:
        raise ValueError(bv + ': source SHA-256 changed')
    title_parts = re.findall(r'《([^》]+)》', item['title'])
    title = '·'.join(title_parts) if title_parts else item['title']
    prefixes = {'民族管弦乐合集': 'orchestra', '民乐独奏与协奏曲': 'solo',
                '民族室内乐合集': 'chamber', '卢亮辉民乐作品': 'lu-lianghui',
                '王惠然民乐作品精选': 'wang-huiran', '彭修文作品集': 'peng-xiuwen',
                '何占豪作品集': 'he-zhanhao', '顾冠仁作品集': 'gu-guanren',
                '刘德海琵琶作品集': 'liu-dehai', 'TA 的视频按最多播放': 'popular'}
    sequence = int(re.search(r'\d+', str(item['sequence'])).group())
    asset_name = f"{prefixes[item['collection']]}-{sequence:03d}_{bv}.pdf"
    encrypted = workspace / 'encrypted' / asset_name
    source_doc = fitz.open(path)
    if source_doc.needs_pass:
        if not source_doc.authenticate(password):
            raise ValueError(bv + ': cannot open source with designated score password')
    if len(source_doc) != item['pages'] or len(source_doc) != source['pages']:
        raise ValueError(bv + ': page count differs from accepted inventory')
    source_streams = stream_digests(source_doc)
    dimensions = sorted({tuple(image[2:4]) for page in source_doc for image in page.get_images()})
    source_doc.save(str(encrypted), encryption=fitz.PDF_ENCRYPT_AES_256,
                    owner_pw=secrets.token_hex(16), user_pw=password,
                    permissions=fitz.PDF_PERM_PRINT | fitz.PDF_PERM_PRINT_HQ | fitz.PDF_PERM_ACCESSIBILITY,
                    garbage=0, clean=False, deflate=False)
    check = fitz.open(encrypted)
    if not check.needs_pass or check.authenticate('') or check.authenticate('invalid-password-for-publication-check'):
        raise ValueError(bv + ': PDF does not require the intended password')
    if not check.authenticate(password) or len(check) != len(source_doc):
        raise ValueError(bv + ': encrypted copy does not open correctly')
    if stream_digests(check) != source_streams:
        raise ValueError(bv + ': encrypted copy changed a page, image or other content stream')
    for index in sorted({0, len(check) // 2, len(check) - 1}):
        if source_doc[index].rect != check[index].rect or source_doc[index].rotation != check[index].rotation:
            raise ValueError(bv + ': encrypted copy changed page geometry')
        matrix = fitz.Matrix(.3, .3)
        if source_doc[index].get_pixmap(matrix=matrix).samples != check[index].get_pixmap(matrix=matrix).samples:
            raise ValueError(bv + ': encrypted copy changed rendered content')
    page_count = len(check)
    check.close()
    source_doc.close()
    sha = digest_file(encrypted)
    size = encrypted.stat().st_size
    query = urllib.parse.urlencode({'name': asset_name, 'label': title + ' · 总谱 PDF'})
    upload_url = f'https://uploads.github.com/repos/{REPOSITORY}/releases/{release_id}/assets?{query}'
    checkpoint = {'bv': bv, 'title': title, 'asset_name': asset_name, 'encrypted_path': str(encrypted),
                  'source_path': str(path), 'source_sha256': source_hash, 'sha256': sha, 'size_bytes': size,
                  'pages': page_count, 'actual_image_dimensions': dimensions, 'password_protected': True,
                  'content_streams_identical': True, 'sample_render_identical': True, 'stage': 'encrypted'}
    json_write(workspace / 'published' / (bv + '.prepared.json'), checkpoint)
    try:
        asset = api_json(upload_url, token, encrypted)
    except Exception as exc:
        # A timeout may already have created an asset. Never retry this mutation blindly.
        checkpoint.update(stage='upload_uncertain', error=type(exc).__name__ + ': ' + str(exc))
        json_write(workspace / 'published' / (bv + '.uncertain.json'), checkpoint)
        raise
    checkpoint['asset'] = {k: asset.get(k) for k in ('id', 'name', 'size', 'digest', 'state', 'browser_download_url', 'url')}
    if asset.get('size') != size or asset.get('state') != 'uploaded' or asset.get('digest') != 'sha256:' + sha:
        checkpoint['stage'] = 'remote_verification_failed'
        json_write(receipt_path, checkpoint)
        raise ValueError(bv + ': remote size/state/SHA-256 mismatch')
    checkpoint.update(stage='uploaded_verified', verified=True,
                      release_id=release_id, release_tag=tag,
                      pdf_url=asset['browser_download_url'])
    json_write(receipt_path, checkpoint)
    encrypted.unlink()
    path.unlink()
    return {'bv': bv, 'title': title, 'pages': page_count, 'bytes': size, 'url': asset['browser_download_url']}


def available_sources(workspace, inventory):
    by_drive = {row.get('drive_file_id'): row for row in inventory if row.get('drive_file_id')}
    by_library = {row.get('library_file_id'): row for row in inventory if row.get('library_file_id')}
    available = {}
    manifests = list((workspace / 'drive_batches').glob('*.verified.json'))
    for path in manifests:
        try:
            rows = json.loads(path.read_text())
        except (OSError, json.JSONDecodeError):
            continue
        for row in rows:
            item = by_drive.get(row.get('drive_file_id'))
            local = row.get('local_path')
            if item and local and Path(local).is_file():
                available[item['bv']] = (item, row)
    for path in (workspace / 'lib_transfers').glob('*.receipt.json'):
        try:
            row = json.loads(path.read_text())
        except (OSError, json.JSONDecodeError):
            continue
        item = by_library.get(row.get('library_file_id'))
        local = row.get('path')
        if item and local and Path(local).is_file() and row.get('page_count_match'):
            available[item['bv']] = (item, row)
    return available


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--workspace', required=True)
    parser.add_argument('--release-id', type=int, required=True)
    parser.add_argument('--tag', required=True)
    parser.add_argument('--workers', type=int, default=3)
    parser.add_argument('--limit', type=int)
    args = parser.parse_args()
    workspace = Path(args.workspace).resolve()
    password = getpass.getpass('Score PDF password (hidden): ')
    token = subprocess.check_output(['gh', 'auth', 'token', '--hostname', 'github.com'], text=True).strip()
    inventory = json.loads((workspace / 'space_inventory.json').read_text())['items']
    for folder in ('published', 'encrypted'):
        (workspace / folder).mkdir(exist_ok=True)
    completed = set()
    for p in (workspace / 'published').glob('BV*.json'):
        data = json.loads(p.read_text())
        if data.get('verified'):
            completed.add(data['bv'])
    unresolved = set()
    for suffix in ('.prepared.json', '.uncertain.json'):
        for path in (workspace / 'published').glob('BV*' + suffix):
            checkpoint = json.loads(path.read_text())
            if checkpoint['bv'] not in completed:
                unresolved.add(checkpoint['bv'])
    if unresolved:
        raise SystemExit('Reconcile existing upload checkpoints against remote asset names, sizes and SHA-256 before restarting: ' + ', '.join(sorted(unresolved)))
    print(json.dumps({'event': 'start', 'total': len(inventory), 'already_uploaded': len(completed)}), flush=True)
    pending = {}
    failures = []
    started = 0
    with concurrent.futures.ProcessPoolExecutor(max_workers=args.workers) as executor:
        while len(completed) < len(inventory):
            for bv, (item, source) in available_sources(workspace, inventory).items():
                if bv in completed or bv in pending.values() or any(x['bv'] == bv for x in failures):
                    continue
                if len(pending) >= args.workers or (args.limit and started >= args.limit):
                    break
                future = executor.submit(publish_one, (item, source, str(workspace), args.release_id, args.tag, password, token))
                pending[future] = bv
                started += 1
            if not pending and (failures or (args.limit and started >= args.limit)):
                break
            done, _ = concurrent.futures.wait(pending, timeout=3, return_when=concurrent.futures.FIRST_COMPLETED) if pending else ([], [])
            for future in done:
                bv = pending.pop(future)
                try:
                    result = future.result()
                    completed.add(bv)
                    print(json.dumps({'event': 'uploaded', 'completed': len(completed), **result}, ensure_ascii=False), flush=True)
                except Exception as exc:
                    failure = {'bv': bv, 'error': str(exc)}
                    failures.append(failure)
                    print(json.dumps({'event': 'failed', **failure}, ensure_ascii=False), flush=True)
            json_write(workspace / 'publication_progress.json', {'total': len(inventory), 'uploaded': len(completed),
                       'active': list(pending.values()), 'failures': failures})
            if not pending:
                time.sleep(3)
    if failures:
        raise SystemExit('Publication stopped for review of ' + str(len(failures)) + ' failed assets.')
    print(json.dumps({'event': 'finished', 'uploaded': len(completed)}), flush=True)


if __name__ == '__main__':
    main()
