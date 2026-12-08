#!/usr/bin/env python3
"""Dispatch one exact Qiaojia request through the native GitHub Actions API.

This bridge never publishes a score, executes transfer-branch code, alters the
trusted publisher, fabricates an Actions event/ref, or changes workflow settings.
It refuses disabled workflows, insufficient permission and a moved main branch.
Without --dispatch it only validates local request/manifest files.
"""
from argparse import ArgumentParser
import base64
from hashlib import sha1, sha256
import json
import os
from pathlib import Path
import re
import sys
from urllib.error import HTTPError
from urllib.parse import quote
from urllib.request import Request, HTTPRedirectHandler, build_opener

REPOSITORY = 'Taitai2025/taitai2025.github.io'
SLUG = 'qiaojia-dayuan'
REQUEST_PATH = '.score-publish-requests/qiaojia-dayuan.json'
MANIFEST_PATH = '.score-transfer/manifest.json'
MIB = 1024 * 1024
HASH = re.compile(r'[0-9a-f]{64}')
COMMIT = re.compile(r'[0-9a-f]{40}')
TAG = re.compile(r'minyue-jianpu-gb2025-qiaojia-dayuan-\d{8}-v[1-9]\d*')
SUFFIXES = ('-combined.pdf', '-parts-01.zip', '-staff-full-score.pdf', '-complete-protected.zip')
EVIDENCE = ('candidate_freeze_sha256', 'content_review_sha256', 'layout_review_sha256')
WORKFLOWS = {'publish_complete': 'publish-complete-score-transfer.yml',
             'pack_direct_parts': 'pack-score-pdf-files.yml'}
# Reviewed at main ef8da9683f13301d6ef022cdc4f4c5536913d45e. A change requires
# actual code review and an explicit bridge update; it is never auto-accepted.
TRUSTED_BLOBS = {
    '.github/workflows/publish-complete-score-transfer.yml': 'f64dab9b75d786c27683b37ce9c073bb0edc02d4',
    'scripts/publish-complete-score-transfer.py': '66e64d0c94506c3178db1a306b03324f74ff53e0',
    '.github/workflows/pack-score-pdf-files.yml': '2eb88d15cb26a15f0e21fba9b16b8675bc8b4931',
    'scripts/pack-direct-parts.py': '89dd57864b06809fec9e1f4e6392841bfe1ec846',
}

def require(value, message):
    if not value:
        raise ValueError(message)

def blob_sha(data):
    return sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()

def validate_request(request):
    fields = {'format', 'repository', 'slug', 'ready', 'action', 'data_commit',
              'manifest_path', 'manifest_sha256', 'tag', *EVIDENCE}
    require(isinstance(request, dict) and set(request) == fields, 'Unexpected request fields')
    require(type(request['format']) is int and request['format'] == 1
            and request['repository'] == REPOSITORY and request['slug'] == SLUG,
            'Wrong request identity')
    require(request['ready'] is True and request['action'] in WORKFLOWS,
            'Request is not an accepted supported action')
    require(COMMIT.fullmatch(request['data_commit'] or ''), 'An exact 40-character data commit is required')
    require(request['manifest_path'] == MANIFEST_PATH and HASH.fullmatch(request['manifest_sha256'] or ''),
            'Unexpected transfer manifest path/hash')
    require(TAG.fullmatch(request['tag'] or ''), 'Wrong Qiaojia edition tag')
    for name in EVIDENCE:
        require(HASH.fullmatch(request[name] or ''), 'Missing accepted evidence identity')
    require('Score-' not in json.dumps(request) and 'Jiumeng-' not in json.dumps(request),
            'A password does not belong in a public request')
    return request

def validate_manifest(raw, request):
    require(len(raw) < MIB and sha256(raw).hexdigest() == request['manifest_sha256'],
            'Pinned manifest bytes/hash differ or exceed the trusted limit')
    manifest = json.loads(raw)
    require(manifest.get('format') == 2 and manifest.get('repository') == REPOSITORY
            and manifest.get('slug') == SLUG and manifest.get('tag') == request['tag'],
            'Manifest identity differs')
    for name in EVIDENCE:
        require(manifest.get(name) == request[name], 'Manifest accepted evidence differs')
    for name in ('independent_content_required_changes', 'independent_layout_required_changes'):
        require(type(manifest.get(name)) is int and manifest[name] == 0, 'Independent review remains open')
    parts = manifest.get('parts', [])
    require(manifest.get('part_count') == 744 and len(parts) == 744
            and len({p.get('filename') for p in parts}) == 744, 'Exact 744-part inventory required')
    for part in parts:
        name = part['filename']
        require(isinstance(name, str) and name.endswith('.pdf') and '/' not in name and '\\' not in name,
                'Unsafe part filename')
        require(type(part.get('pages')) is int and part['pages'] > 0
                and type(part.get('bytes')) is int and part['bytes'] > 0
                and HASH.fullmatch(part.get('sha256', '')), 'Actual part identity missing')
    assets = manifest.get('assets', [])
    require(len(assets) == 4 and {a.get('name') for a in assets} == {SLUG + s for s in SUFFIXES},
            'Exact four public assets required')
    for asset in assets:
        require(type(asset.get('bytes')) is int and 0 < asset['bytes'] <= 250 * MIB
                and HASH.fullmatch(asset.get('sha256', '')), 'Invalid public asset identity')
        chunks = asset.get('chunks', [])
        require(isinstance(chunks, list) and 1 <= len(chunks) <= 400, 'Invalid transfer chunk count')
        for number, chunk in enumerate(chunks, 1):
            require(chunk.get('path') == f'chunks/{asset["name"]}/{number:04d}.b64', 'Unexpected chunk path')
            require(type(chunk.get('bytes')) is int and 0 < chunk['bytes'] <= 8 * MIB
                    and HASH.fullmatch(chunk.get('sha256', '')), 'Invalid transfer chunk identity')
    require(sum(a['bytes'] for a in assets) < 450 * MIB, 'Four assets exceed the unchanged transfer budget')
    require('Score-' not in raw.decode() and 'Jiumeng-' not in raw.decode(), 'A password does not belong in the manifest')
    return manifest

def validate_runtime(env, event):
    require(env.get('GITHUB_ACTIONS') == 'true' and env.get('GITHUB_REPOSITORY') == REPOSITORY
            and env.get('GITHUB_REF') == 'refs/heads/main' and env.get('GITHUB_EVENT_NAME') == 'push',
            'Bridge runs only on an authentic push to this repository main')
    require(COMMIT.fullmatch(env.get('GITHUB_SHA', '')), 'Missing real Actions commit')
    require(event.get('ref') == 'refs/heads/main' and event.get('after') == env['GITHUB_SHA']
            and event.get('repository', {}).get('full_name') == REPOSITORY
            and event.get('deleted') is False and event.get('forced') is False,
            'Push event identity is not exact or is forced/deleted')

def dispatch_payload(request):
    if request['action'] == 'publish_complete':
        return {'ref': 'main', 'inputs': {'data_commit': request['data_commit']}}
    return {'ref': 'main', 'inputs': {'slugs': SLUG, 'indexes_only': False}}

class NoRedirect(HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, msg, headers, newurl):
        return None

class API:
    def __init__(self, token):
        require(isinstance(token, str) and token, 'Repository workflow token is unavailable')
        self.token = token
        self.opener = build_opener(NoRedirect())

    def call(self, suffix, method='GET', data=None):
        require(suffix.startswith('/') and '..' not in suffix and '\\' not in suffix,
                'API path is outside the fixed repository')
        url = 'https://api.github.com/repos/' + REPOSITORY + suffix
        headers = {'Accept': 'application/vnd.github+json', 'Authorization': 'Bearer ' + self.token,
                   'X-GitHub-Api-Version': '2026-03-10', 'User-Agent': 'accepted-qiaojia-dispatch'}
        payload = None if data is None else json.dumps(data, separators=(',', ':')).encode()
        request = Request(url, data=payload, method=method, headers=headers)
        try:
            with self.opener.open(request, timeout=45) as response:
                raw = response.read(16 * MIB + 1)
                require(len(raw) <= 16 * MIB, 'Unexpectedly large repository API response')
                require(response.status in (200, 204), 'Unexpected repository API response status')
                return None if not raw else json.loads(raw)
        except HTTPError as error:
            # No response bodies, headers or tokens are logged. Respect denial.
            raise ValueError('Repository API refused HTTP ' + str(error.code)
                             + '; no permission or workflow setting was changed') from None

    def file(self, path, ref):
        require(COMMIT.fullmatch(ref), 'Repository file read must be pinned to an exact commit')
        obj = self.call('/contents/' + quote(path, safe='/') + '?ref=' + ref)
        require(obj.get('type') == 'file' and COMMIT.fullmatch(obj.get('sha', '')), 'Expected a repository file')
        if obj.get('encoding') != 'base64':
            blob = self.call('/git/blobs/' + obj['sha'])
        else:
            blob = obj
        require(blob.get('encoding') == 'base64', 'Repository file encoding unavailable')
        raw = base64.b64decode(''.join(blob.get('content', '').split()), validate=True)
        require(len(raw) == obj['size'] and blob_sha(raw) == obj['sha'], 'Repository blob identity differs')
        return raw, obj['sha']

def check_pack_prerequisites(api, manifest, head):
    release = api.call('/releases/tags/' + quote(manifest['tag'], safe=''))
    require(release.get('draft') is False and release.get('tag_name') == manifest['tag'],
            'Public accepted release must exist before direct-part publishing')
    existing = {x['name']: x for x in release.get('assets', [])}
    for expected in manifest['assets']:
        actual = existing.get(expected['name'], {})
        require(actual.get('size') == expected['bytes'] and actual.get('state') == 'uploaded',
                'Published release asset identity/size differs')
        if actual.get('digest') is not None:
            require(actual['digest'] == 'sha256:' + expected['sha256'], 'Published asset digest differs')
    raw, _ = api.file('scores/data/works.json', head)
    works = json.loads(raw)
    rows = [w for w in works if w.get('slug') == SLUG]
    require(len(rows) == 1 and rows[0].get('partCount') == 744, 'Current main catalogue lacks exact Qiaojia edition')
    entries = [x for field in ('combined', 'parts', 'fullScores', 'packages') for x in rows[0].get(field, [])]
    require(len(entries) == 4, 'Current site must contain exactly the four release assets')
    for asset in manifest['assets']:
        url = 'https://github.com/' + REPOSITORY + '/releases/download/' + manifest['tag'] + '/' + asset['name']
        matches = [x for x in entries if x.get('url') == url]
        require(len(matches) == 1 and matches[0].get('bytes') == asset['bytes']
                and matches[0].get('sha256') == asset['sha256'], 'Current catalogue asset differs')
    raw, _ = api.file('scores/parts-index.js', head)
    text = raw.decode()
    prefix = 'window.SCORE_PARTS = '
    require(text.startswith(prefix) and text.rstrip().endswith(';'), 'Unexpected part index wrapper')
    parts = json.loads(text[len(prefix):].rstrip().removesuffix(';')).get(SLUG, [])
    expected = [{'filename': p['filename'], 'pages': p['pages']} for p in manifest['parts']]
    require(parts == expected, 'Current main part index differs from accepted inventory')

def run_dispatch(api, request_raw, env, event):
    validate_runtime(env, event)
    request = validate_request(json.loads(request_raw))
    head = env['GITHUB_SHA']
    require(api.call('/git/ref/heads/main').get('object', {}).get('sha') == head, 'Main advanced; submit a newly reviewed request')
    remote, _ = api.file(REQUEST_PATH, head)
    require(remote == request_raw, 'Local request is not the exact current main file')
    for path, expected in TRUSTED_BLOBS.items():
        _, actual = api.file(path, head)
        require(actual == expected, 'Trusted workflow/script changed; explicit review required')
    raw, _ = api.file(MANIFEST_PATH, request['data_commit'])
    manifest = validate_manifest(raw, request)
    workflow = WORKFLOWS[request['action']]
    status = api.call('/actions/workflows/' + workflow)
    require(status.get('state') == 'active' and status.get('path') == '.github/workflows/' + workflow,
            'Trusted workflow is disabled or mismatched; its setting will not be changed')
    if request['action'] == 'pack_direct_parts':
        check_pack_prerequisites(api, manifest, head)
    require(api.call('/git/ref/heads/main').get('object', {}).get('sha') == head, 'Main moved during validation; no dispatch performed')
    receipt = api.call('/actions/workflows/' + workflow + '/dispatches', method='POST', data=dispatch_payload(request))
    return {'status': 'NATIVE_WORKFLOW_DISPATCH_ACCEPTED_NOT_PUBLICATION_PROOF', 'workflow': workflow,
            'request_commit': head, 'data_commit': request['data_commit'],
            'manifest_sha256': request['manifest_sha256'], 'receipt': receipt}

def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('--request', type=Path, default=Path(REQUEST_PATH))
    ap.add_argument('--manifest', type=Path, help='Offline validation only')
    ap.add_argument('--dispatch', action='store_true')
    args = ap.parse_args()
    require(args.request.is_file() and not args.request.is_symlink(), 'A regular accepted request file is required')
    raw = args.request.read_bytes()
    require(len(raw) < 16384, 'Request exceeds narrow bridge scope')
    if args.dispatch:
        require(args.manifest is None and args.request.resolve() == (Path.cwd() / REQUEST_PATH).resolve(),
                'Live bridge accepts only its fixed current-main request path')
        event = json.loads(Path(os.environ['GITHUB_EVENT_PATH']).read_text())
        result = run_dispatch(API(os.environ.get('GH_TOKEN')), raw, os.environ, event)
    else:
        require(args.manifest is not None, 'Offline validation requires the actual pinned manifest')
        request = validate_request(json.loads(raw))
        validate_manifest(args.manifest.read_bytes(), request)
        result = {'status': 'LOCAL_REQUEST_VALIDATED_NOT_DISPATCHED', 'action': request['action']}
    print(json.dumps(result, ensure_ascii=False, indent=2))

if __name__ == '__main__':
    try:
        main()
    except (ValueError, KeyError, OSError, TypeError) as error:
        print('Qiaojia dispatch stopped: ' + str(error), file=sys.stderr)
        raise SystemExit(1)
