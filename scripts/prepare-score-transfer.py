#!/usr/bin/env python3
"""Prepare data-only transfer chunks from an accepted encrypted release package.

The output is for a temporary repository branch. It contains no opening password,
unprotected score, private review images, editable source, or executable code.
"""
from argparse import ArgumentParser
import base64
from hashlib import sha256
import json
from pathlib import Path
import textwrap
from zipfile import ZipFile


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('package_config', type=Path)
    ap.add_argument('output', type=Path)
    ap.add_argument('--content-review', type=Path, required=True)
    ap.add_argument('--layout-review', type=Path, required=True)
    ap.add_argument('--chunk-chars', type=int, default=4000000)
    args = ap.parse_args()
    assert 4000 <= args.chunk_chars <= 7800000 and args.chunk_chars % 4 == 0
    cfg = json.loads(args.package_config.read_text())
    released = Path(cfg['output'])
    receipt = json.loads((released / 'package_evidence/RELEASE_ASSET_MANIFEST.json').read_text())
    assert receipt['independent_content_remaining_required_changes'] == 0
    assert receipt['independent_layout_remaining_required_changes'] == 0
    assert digest(args.content_review) == cfg['acceptance_identities'][str(args.content_review)]
    assert digest(args.layout_review) == cfg['acceptance_identities'][str(args.layout_review)]
    freeze = Path(cfg['candidate']) / cfg['candidate_freeze']
    assert digest(freeze) == cfg['acceptance_identities'][str(freeze)]
    args.output.mkdir(parents=True, exist_ok=False)
    manifest = {
        'format': 1, 'repository': 'Taitai2025/taitai2025.github.io',
        'slug': cfg['slug'], 'tag': cfg['tag'],
        'title': cfg['work'] + '｜' + cfg['version'], 'body': cfg['release_body'],
        'independent_content_required_changes': 0, 'independent_layout_required_changes': 0,
        'candidate_freeze_sha256': digest(freeze),
        'content_review_sha256': digest(args.content_review),
        'layout_review_sha256': digest(args.layout_review),
        'part_count': cfg['parts_count'], 'parts': [], 'assets': [],
    }
    for key in ('combined', 'parts'):
        record = receipt[key]
        source = released / 'public_assets' / record['url'].rsplit('/', 1)[1]
        assert source.stat().st_size == record['bytes'] and digest(source) == record['sha256']
        a = {'name': source.name, 'bytes': source.stat().st_size, 'sha256': digest(source), 'chunks': []}
        if key == 'combined':
            a['pages'] = cfg['combined_pages']
        else:
            indices = {r['filename']: r['pages'] for r in receipt['part_index']}
            with ZipFile(source) as z:
                assert set(z.namelist()) == set(indices)
                for name in z.namelist():
                    data = z.read(name)
                    manifest['parts'].append({'filename': name, 'pages': indices[name],
                                              'bytes': len(data), 'sha256': sha256(data).hexdigest()})
        encoded = base64.b64encode(source.read_bytes()).decode('ascii')
        for index, start in enumerate(range(0, len(encoded), args.chunk_chars), 1):
            name = f'{key}-{index:03d}.b64'
            text = '\n'.join(textwrap.wrap(encoded[start:start + args.chunk_chars], 120)) + '\n'
            p = args.output / name
            p.write_text(text, encoding='ascii')
            a['chunks'].append({'path': name, 'bytes': p.stat().st_size, 'sha256': digest(p)})
        manifest['assets'].append(a)
    p = args.output / 'manifest.json'
    p.write_text(json.dumps(manifest, ensure_ascii=False, indent=2) + '\n')
    print(json.dumps({'directory': str(args.output), 'manifest_sha256': digest(p),
                      'chunks': sum(len(a['chunks']) for a in manifest['assets']),
                      'status': 'prepared_not_committed_or_published'}, ensure_ascii=False))


if __name__ == '__main__':
    main()
