#!/usr/bin/env python3
"""Project verified inventory/receipts into the protected reader's catalogue.

Only allowlisted musical metadata and verified release download URLs are emitted.
The resulting full catalogue must stay outside the public GitHub Pages repository.
"""
import argparse
import collections
import json
from pathlib import Path
import re

GROUPS = [
    ('orchestra', '民族管弦乐合集'), ('solo', '民乐独奏与协奏曲'),
    ('chamber', '民族室内乐合集'), ('lu-lianghui', '卢亮辉民乐作品'),
    ('wang-huiran', '王惠然民乐作品精选'), ('peng-xiuwen', '彭修文作品集'),
    ('he-zhanhao', '何占豪作品集'), ('gu-guanren', '顾冠仁作品集'),
    ('liu-dehai', '刘德海琵琶作品集'), ('popular', 'TA 的视频按最多播放'),
]


def title_of(row):
    value = row['title'].strip()
    # A quoted parent work inside a parenthesis is not this item's title.
    if '《' in value and any(0 <= value.find(mark) < value.find('《') for mark in ('（', '(')):
        return value
    quoted_titles = re.findall(r'《([^》]+)》', value)
    if len(quoted_titles) > 1:
        return value
    quoted = re.search(r'《([^》]+)》', value)
    return quoted.group(1).strip() if quoted else value


def ensemble_of(row, known):
    original = row.get('source_video_title') or row['title']
    text = re.sub(r'《[^》]*》', '', original).split('；')[0].split(';')[0]
    existing = known.get(row['bv'], {}).get('kind')
    mapping = {'独奏': '民乐独奏', '协奏曲': '民乐协奏', '独奏与钢琴': '独奏与钢琴',
               '民族管弦乐': '民族管弦乐', '室内乐': '民族室内乐', '民乐合奏': '民乐合奏',
               '声乐与室内乐': '声乐与乐队', '民族声乐与乐队': '声乐与乐队'}
    if existing in mapping:
        return mapping[existing]
    if re.search(r'合唱|独唱|女声|男声|声乐|混声', text):
        return '声乐与乐队'
    if re.search(r'与钢琴|钢琴伴奏', text):
        return '独奏与钢琴'
    if '独奏' in text:
        return '民乐独奏'
    if re.search(r'协奏|与民族|与民管|与西管|与管弦|与乐队|与弦乐|与交响', text):
        return '民乐协奏'
    if row['collection'] == '民族室内乐合集' or re.search(r'室内乐|重奏', text):
        return '民族室内乐'
    if row['collection'] == '民族管弦乐合集' or re.search(r'民族管弦|民族交响', text):
        return '民族管弦乐'
    if '管弦乐' in text:
        return '交响管弦乐'
    if '合奏' in text:
        return '民乐合奏'
    if row['collection'] == '民乐独奏与协奏曲':
        return '独奏／协奏（编制见原谱）'
    return '编制见原谱'


def quality_of(row):
    declared = row['resolution']
    for label in ('4K', '1440P', '1080P', '720P'):
        if label.lower() in declared.lower():
            return label
    # Keep a cropped or nonstandard source's exact declared resolution rather
    # than promoting it to a standard resolution it does not meet.
    return declared


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--workspace', required=True)
    parser.add_argument('--output', required=True)
    parser.add_argument('--date', required=True)
    parser.add_argument('--corrections', required=True, help='Private metadata-corrections.json input')
    parser.add_argument('--require-all', action='store_true')
    parser.add_argument('--require-published', action='store_true')
    args = parser.parse_args()
    workspace = Path(args.workspace)
    root = Path(__file__).resolve().parent.parent
    source = json.loads((workspace / 'space_inventory.json').read_text())
    known = {row['id']: row for row in json.loads((root / 'scores/sources/jiumeng-quq/catalog.json').read_text())['videos']}
    output = Path(args.output).resolve()
    if output.is_relative_to(root):
        raise ValueError('The full catalogue must be written outside the public website repository')
    corrections = json.loads(Path(args.corrections).read_text())
    group_ids = {title: ident for ident, title in GROUPS}
    receipts = {}
    for path in (workspace / 'published').glob('BV*.json'):
        receipt = json.loads(path.read_text())
        if receipt.get('verified') and receipt.get('stage') == 'uploaded_verified':
            receipts[receipt['bv']] = receipt
    expected_ids = {row['bv'] for row in source['items']}
    if args.require_all and set(receipts) != expected_ids:
        raise ValueError(f"Upload receipts differ from inventory: missing={sorted(expected_ids-set(receipts))}, extra={sorted(set(receipts)-expected_ids)}")
    if args.require_published:
        evidence = json.loads((workspace / 'final_release.json').read_text())
        if evidence.get('draft') is not False or evidence.get('asset_count') != len(expected_ids):
            raise ValueError('Final release readback must show a published release and the exact expected asset count')
        if any(receipt.get('release_id') != evidence['id'] for receipt in receipts.values()):
            raise ValueError('The final release and per-file upload receipts disagree')
    items = []
    for row in source['items']:
        receipt = receipts.get(row['bv'])
        if receipt is None:
            continue
        if receipt['pages'] != row['pages']:
            raise ValueError(row['bv'] + ': receipt and source page counts disagree')
        url = receipt['pdf_url']
        if args.require_published and '/untagged-' in url:
            raise ValueError(row['bv'] + ': a draft release URL cannot be published')
        groups = [{'id': group_ids[row['collection']], 'sequence': row['sequence']}]
        if row.get('rank') is not None and groups[0]['id'] != 'popular':
            groups.append({'id': 'popular', 'sequence': row['rank']})
        dimensions = ' / '.join(' × '.join(str(n) for n in dims) for dims in receipt.get('actual_image_dimensions', []))
        if dimensions:
            dimensions += ' px'
        items.append({
            'id': row['bv'], 'title': title_of(row), 'composer': row.get('composer') or '',
            'ensemble': ensemble_of(row, known), 'resolution': quality_of(row),
            'pages': receipt['pages'], 'bytes': receipt['size_bytes'], 'collections': groups,
            'pdfUrl': url, 'sourceUrl': row['source_url'], 'sha256': receipt['sha256'],
            'sourceTitle': row.get('source_video_title') or row['title'],
            'contentNote': row.get('cover_introduction') or '', 'imageDimensions': dimensions,
            'sourceLimitations': row.get('source_limitations') or [],
            'sourceAnnotations': row.get('source_annotations') or [],
            'aliases': list(dict.fromkeys(v for v in [row['title'], row.get('full_title'), row.get('source_video_title')] if v)),
            'note': '',
        })
        item = items[-1]
        correction = corrections.get(row['bv'], {})
        for field in ('title', 'composer', 'ensemble', 'note'):
            if field in correction:
                item[field] = correction[field]
        for field in ('aliases', 'sourceAnnotations'):
            item[field] = list(dict.fromkeys([*item[field], *correction.get(field, [])]))
    if len({item['id'] for item in items}) != len(items) or len({item['pdfUrl'] for item in items}) != len(items):
        raise ValueError('Repeated video or download in projected catalogue')
    catalogue = {'updatedAt': args.date, 'passwordProtected': True,
              'collections': [{'id': ident, 'title': title if ident != 'popular' else '最多播放 · 已归档'} for ident, title in GROUPS],
              'items': items}
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(catalogue, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')
    print(json.dumps({'count': len(items), 'pages': sum(i['pages'] for i in items),
                      'sourceLimited': sum(bool(i['sourceLimitations']) for i in items),
                      'ensembles': dict(collections.Counter(i['ensemble'] for i in items))}, ensure_ascii=False))


if __name__ == '__main__':
    main()
