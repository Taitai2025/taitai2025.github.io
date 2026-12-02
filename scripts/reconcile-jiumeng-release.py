#!/usr/bin/env python3
"""Reconcile the exact PDF set, update public labels, then publish its release."""
import argparse
import concurrent.futures
from datetime import datetime, timezone
import json
from pathlib import Path
import subprocess

REPOSITORY = 'Taitai2025/taitai2025.github.io'


def api(endpoint, payload=None, paginate=False):
    args = ['gh', 'api', 'repos/' + REPOSITORY + '/' + endpoint]
    if payload is not None:
        args += ['--method', 'PATCH', '--input', '-']
    if paginate:
        args += ['--paginate']
    result = subprocess.run(args, input=json.dumps(payload, ensure_ascii=False) if payload is not None else None,
                            text=True, capture_output=True, check=True)
    if paginate:
        decoder, remaining, pages = json.JSONDecoder(), result.stdout, []
        while remaining.strip():
            remaining = remaining.lstrip()
            value, end = decoder.raw_decode(remaining)
            pages.append(value)
            remaining = remaining[end:]
        return pages
    return json.loads(result.stdout)


def save(path, data):
    path = Path(path)
    temporary = path.with_suffix('.tmp')
    temporary.write_text(json.dumps(data, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')
    temporary.replace(path)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--workspace', required=True)
    parser.add_argument('--release-id', required=True, type=int)
    parser.add_argument('--catalog', required=True)
    parser.add_argument('--publish', action='store_true')
    args = parser.parse_args()
    workspace = Path(args.workspace)
    expected = {x['bv']: x for x in json.loads((workspace / 'space_inventory.json').read_text())['items']}
    records = {}
    for path in (workspace / 'published').glob('BV*.json'):
        row = json.loads(path.read_text())
        if row.get('verified') and row.get('stage') == 'uploaded_verified':
            records[row['bv']] = row
    if set(records) != set(expected):
        raise ValueError('Expected PDF IDs and verified upload receipts differ')
    if len({row['source_sha256'] for row in records.values()}) != len(records):
        raise ValueError('Duplicate source bytes need review before the release can be published')
    catalogue = json.loads(Path(args.catalog).read_text())
    public = {row['id']: row for row in catalogue['items']}
    if set(public) != set(expected):
        raise ValueError('Public catalogue and expected PDF IDs differ')
    release = api('releases/' + str(args.release_id))
    assets = [asset for page in api(f'releases/{args.release_id}/assets?per_page=100', paginate=True) for asset in page]
    by_id = {asset['id']: asset for asset in assets}
    if set(by_id) != {row['asset']['id'] for row in records.values()}:
        raise ValueError('The release contains missing or unexpected assets')
    label_changes = []
    for bv, row in records.items():
        asset = by_id[row['asset']['id']]
        if row['release_id'] != args.release_id or row['pages'] != expected[bv]['pages']:
            raise ValueError(bv + ': release or page provenance differs')
        if asset['size'] != row['size_bytes'] or asset.get('digest') != 'sha256:' + row['sha256'] or asset['state'] != 'uploaded':
            raise ValueError(bv + ': remote asset does not match its local verified bytes')
        label = public[bv]['title'] + ' · 总谱 PDF'
        if asset.get('label') != label:
            label_changes.append((asset['id'], label))
    print(json.dumps({'event': 'reconciled', 'assets': len(assets), 'label_changes': len(label_changes)}, ensure_ascii=False), flush=True)

    def set_label(change):
        ident, label = change
        result = api('releases/assets/' + str(ident), {'label': label})
        if result['label'] != label:
            raise ValueError('Release label readback differs')
        return ident

    if args.publish:
        with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
            list(pool.map(set_label, label_changes))
        count, pages = len(records), sum(row['pages'] for row in records.values())
        notes = f'''# 久梦曲谱同步总谱归档 · {catalogue['updatedAt']}

本批实际收录 **{count} 份 PDF、{pages:,} 页**，以原视频版本去重。目录支持曲名、署名、编制、合集、画质检索，并保留原合集与播放排行的编号。

目录：https://taitai2025.github.io/scores/library/jiumeng/

PDF 采用打开密码保护，查阅方式沿用国乐谱汇的联系入口。封面、介绍及已归档谱面保持原文件内容；原视频的节选、缺页、缺声部及其他限制在对应目录条目中保留。

本批已核对实际页数、PDF 结构、加密前后内容流及抽样渲染，所有上传文件的 SHA-256 与大小均通过远端回执核验。文件校验不替代音乐逐音审校。
'''
        api('releases/' + str(args.release_id), {'draft': False, 'make_latest': 'false', 'body': notes})
        release = api('releases/' + str(args.release_id))
        if release.get('draft') is not False:
            raise ValueError('Release is still a draft')
        assets = [asset for page in api(f'releases/{args.release_id}/assets?per_page=100', paginate=True) for asset in page]
        by_id = {asset['id']: asset for asset in assets}
        if set(by_id) != {row['asset']['id'] for row in records.values()}:
            raise ValueError('Release asset set changed during publication')
        for bv, row in records.items():
            asset = by_id[row['asset']['id']]
            if asset['digest'] != 'sha256:' + row['sha256'] or asset['size'] != row['size_bytes']:
                raise ValueError(bv + ': published bytes differ')
            if '/untagged-' in asset['browser_download_url'] or '/releases/download/' + release['tag_name'] + '/' not in asset['browser_download_url']:
                raise ValueError(bv + ': release URL is not final')
            row['asset'] = {key: asset.get(key) for key in ('id', 'name', 'label', 'size', 'digest', 'state', 'browser_download_url', 'url')}
            row['pdf_url'] = asset['browser_download_url']
            save(workspace / 'published' / (bv + '.json'), row)
        evidence = {key: release.get(key) for key in ('id', 'tag_name', 'name', 'draft', 'html_url', 'published_at', 'target_commitish')}
        evidence.update(asset_count=len(assets), pages=pages, size_bytes=sum(row['size_bytes'] for row in records.values()),
                        sha256_verified_count=len(assets), checked_at=datetime.now(timezone.utc).isoformat())
        save(workspace / 'final_release.json', evidence)
        print(json.dumps({'event': 'published_verified', **evidence}, ensure_ascii=False), flush=True)


if __name__ == '__main__':
    main()
