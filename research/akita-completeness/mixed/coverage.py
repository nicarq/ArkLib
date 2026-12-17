from collections import Counter
from math import ceil
from fractions import Fraction as F
from pathlib import Path
import json

from patterns import plan
from moments import HERE, SCALE, BUDGET, WIDTH, kind, segments, envelope
from profiles import energy
from report import CASES

def full_rows(active):
    return {6*k//256 for k in active if 6*k//256==(6*k+5)//256}

def checks():
    rows = Counter(6*k//256 for k in range(2560) if 6*k//256==(6*k+5)//256)
    assert len(rows)==60 and min(rows.values())==42
    miss = min(sum(rows[j] for j in range(r,60,8))-max(rows[j] for j in range(r,60,8))
               for r in range(8))
    for r in range(60):
        indices = sorted(j for z,g in segments() if z==r%8 for j in g)
        assert indices==sorted((15808+128*r+i)%1024 for i in range(128))
        for z,g in segments():
            if z==r%8:
                cells = [15808+128*r+i for i in range(128) if (15808+128*r+i)%1024 in g]
                assert len(cells)==len(g) and len(set(i//1024 for i in cells))==1
                assert cells[0]%16==0 and len(g)%16==0
    assert all(len({(15808+128*r+(j-448-128*r)%1024)//1024 for r in range(z,60,8)})
               ==len(range(z,60,8)) for z,g in segments() for j in g)
    assert [(n,k) for _,_,n,k,_ in plan()]==[(2560,128),(256,129),(1024,129),(512,129)]
    assert Counter(3*j%512 for j in range(1024))==Counter({j:2 for j in range(512)})
    return 2560-miss+1

def occupancy(name):
    if name.startswith("scatter"):
        entries = [tuple(map(int,row.split())) for row in Path(name+".root").read_text().splitlines()]
        assert len(entries)==len({(b,k) for b,k,_ in entries})==56
        assert all(0<=k<2560 and 0<=b<1024 and abs(x)==1 for b,k,x in entries)
        active = {k for _,k,_ in entries}
        return counts(active)
    assert name in {"field","constant","alternating"}
    options = [counts(range(d,2560,5)) for d in range(5)]
    return [min(v) for v in zip(*options)]

def counts(active):
    r = Counter(v%8 for v in full_rows(active))
    return [r[i] for i in range(8)]

def analyze(name,covered):
    sha,v = energy(name)
    assert sha==json.loads((HERE.parent/"reference/profiles.json").read_text())[name]["sha256"]
    low = v[:3072:3]
    mid = v[1:3072:3]
    assert len(low)==len(mid)==1024
    removed = Counter()
    for r,g in segments():
        if r in covered:
            for j in g:
                v[3*j] = 0
                removed[3*j%512] += 1
    v[5712:5904] = [224]*192
    g = sum(envelope(sum(v[i::512]),kind(i),removed[i]) for i in range(512))
    assert F(g,SCALE)<=BUDGET
    def milli(vals):
        return ceil(F(sum(vals)*1000,WIDTH*len(vals)))
    print(name,sum(removed.values()),milli(low),milli(mid),max(low),
          ceil(F(g*10**6,SCALE)),sep="\t")

if __name__=="__main__":
    print("sufficient_active_columns",checks(),sep="\t")
    print("case\tremoved\tlow_milli\tmiddle_milli\tmax_low\tresidual_ppm")
    hashes = json.loads((HERE.parent/"reference/profiles.json").read_text())
    for case in CASES:
        assert hashes[case]["sha256"]==energy(case)[0]
        actual = list(map(int,Path(case+".check").read_text().split()))
        assert len(actual)==14 and sum(actual[8:])==1024
        available = {r for r,v in enumerate(actual[:8]) if v>=2}
        if case in ("scatter6","scatter56","constant","alternating","field"):
            hits = occupancy(case)
            assert min(hits)>=2 and all(x<=y for x,y in zip(hits,actual))
        else:
            assert not available
        analyze(case,available)
