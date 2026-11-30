"""Project the latest public GitHub discussion metadata to a small JSON feed."""

import argparse
from datetime import datetime
import json
import os
from pathlib import Path
from urllib.request import Request, urlopen

QUERY = """
{
  repository(owner: "Taitai2025", name: "taitai2025.github.io") {
    isPrivate
    discussions(first: 40, orderBy: {field: UPDATED_AT, direction: DESC}) {
      nodes {
        number title updatedAt
        author { login }
        category { slug }
        comments(first: 1) { totalCount }
      }
    }
  }
}
"""


def project(reply):
    repository = reply.get('data', {}).get('repository') if not reply.get('errors') else None
    if not repository or repository.get('isPrivate') is not False:
        raise ValueError('A public forum response is required')
    threads = []
    for item in repository['discussions']['nodes']:
        number, title, updated = item['number'], item['title'], item['updatedAt']
        category = item['category']['slug']
        author = (item['author'] or {}).get('login', '')
        replies = item['comments']['totalCount']
        if type(number) is not int or number < 1 or type(replies) is not int or replies < 0:
            raise ValueError('Unexpected discussion ID or comment count')
        datetime.fromisoformat(updated)
        threads.append(dict(number=number, title=title[:300], category=category, author=author, updated=updated, replies=replies))
    return {'version': 1, 'threads': threads}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    parser.add_argument('--response', type=Path, help='Use an existing official GraphQL response')
    parser.add_argument('--query-file', type=Path, help='Write the query request JSON without contacting GitHub')
    opts = parser.parse_args()
    request_body = json.dumps({'query': QUERY}).encode('utf-8')
    if opts.query_file:
        opts.query_file.write_bytes(request_body)
        return
    if opts.response:
        reply = json.loads(opts.response.read_text(encoding='utf-8-sig'))
    else:
        request = Request('https://api.github.com/graphql', data=request_body, headers={
            'Accept': 'application/vnd.github+json',
            'Authorization': 'Bearer ' + os.environ['GH_TOKEN'],
            'Content-Type': 'application/json',
            'X-GitHub-Api-Version': '2022-11-28',
        })
        with urlopen(request, timeout=20) as response:
            reply = json.load(response)
    opts.output.write_text(json.dumps(project(reply), ensure_ascii=False, indent=2)+'\n', encoding='utf-8', newline='\n')


if __name__ == '__main__':
    main()
