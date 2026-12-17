from functools import lru_cache
from pathlib import Path
import csv
import json

D=10**6
N=1024

def upper(k,x):
    assert 0<x<D
    a=x**N
    s=a
    for i in range(N,k,-1):
        a=a*i*(D-x)//((N-i+1)*x)
        s+=a
    return s

@lru_cache(None)
def lower(k):
    if not k:return 0
    left,right=0,D
    while right-left>1:
        x=(left+right)//2
        if 400*upper(k,x)<D**N:left=x
        else:right=x
    return left

def interval(count):
    return [count,lower(count),D-lower(N-count)]
def report(name):
    with (Path(__file__).resolve().parent/(name+'.csv')).open() as f:
        rows=[{k:int(v) for k,v in r.items()} for r in csv.DictReader(f)]
    assert len(rows)==N
    for i,r in enumerate(rows):
        assert i==r['trial']
        passed=r['firstMin']>=-528 and r['firstMax']<=495
        assert passed==(r['attempt']==1)
        if passed:assert r['firstW']==r['selectedW']
        if r['attempt']:
            assert r['selectedMin']>=-528 and r['selectedMax']<=495
    return dict(first_rejected=interval(sum(r['attempt']!=1 for r in rows)),
                first_over_940m=interval(sum(r['firstW']>940000000 for r in rows)),
                selected_over_940m=interval(sum(r['selectedW']>940000000 for r in rows)),
                selected_over_cap=interval(sum(r['selectedW']>1122345803 for r in rows)),
                exhausted=interval(sum(not r['attempt'] for r in rows)),
                min_W=min(r['selectedW'] for r in rows if r['attempt']),
                max_W=max(r['selectedW'] for r in rows if r['attempt']),
                max_attempt=max(r['attempt'] for r in rows))

if __name__=='__main__':
    print(json.dumps({name:report(name) for name in ['repeated','distinct']},indent=2))
