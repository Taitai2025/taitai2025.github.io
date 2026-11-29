#!/usr/bin/env python3
"""Read JSON/Git objects only; does not import or execute contributor code."""
import argparse
import json
import re
from pathlib import Path
import sys
sys.dont_write_bytecode=True
from orchestra_contributions import ROOT,load_all,scoped_changes

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--repo',type=Path,default=ROOT)
    p.add_argument('--slug')
    p.add_argument('--base',help='Full trusted base commit SHA for a scoped PR')
    p.add_argument('--head',help='Full proposed commit SHA; objects are read without checkout')
    p.add_argument('--target-branch',help='Actual PR base branch: orchestra/<slug> or main')
    a=p.parse_args()
    if bool(a.base)!=bool(a.head):p.error('--base and --head must be supplied together')
    if a.base:
        if not (a.slug or a.target_branch):p.error('scoped PR checks require --slug or --target-branch to bind the intended orchestra')
        chosen=a.slug
        if a.target_branch and a.target_branch!='main':
            match=re.fullmatch(r'orchestra/([a-z0-9]+(?:-[a-z0-9]+)*)',a.target_branch)
            if not match:p.error('target branch must be main or orchestra/<slug>')
            if chosen and chosen!=match[1]:p.error('slug does not match target branch')
            chosen=match[1]
        slug,count,record=scoped_changes(a.repo,a.base,a.head,chosen)
        result={'passed':True,'scope':'one-orchestra-committed-PR','slug':slug,'changedPaths':count,'events':len(record['events']),'media':len(record['media'])}
    else:
        records=load_all(a.repo)
        if a.slug:
            if a.slug not in records:raise ValueError('没有该乐团的投稿目录')
            records={a.slug:records[a.slug]}
        result={'passed':True,'scope':'public-data-validation','orchestras':{s:{'state':r['profile']['state'],'events':len(r['events']),'media':len(r['media'])} for s,r in records.items()}}
    print(json.dumps(result,ensure_ascii=False))

if __name__=='__main__':
    try:main()
    except (ValueError,KeyError,TypeError,OSError) as e:
        print(json.dumps({'passed':False,'error':str(e)},ensure_ascii=False));raise SystemExit(1)
