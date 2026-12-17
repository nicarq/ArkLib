from pathlib import Path
import json

from budget import HERE, TABLE, BASE, ANY, SPAN, LOW, IMAGE, SCALE, kind
from moments import segments
from profiles import price as previous, scatter_tail, ppm
from report import CASES, energy

def price(e):
    return TABLE[min((e+49)//50,len(TABLE)-1)][1]

def score(values,counts,rule):
    x = list(values)
    x[5712:5904] = [224]*192
    removed = set()
    for b in rule.plan.blocks:
        for s in range(3312+80*b,3312+80*(b+1)):
            removed.add(s)
            x[s] = IMAGE
    cells = set()
    for r,g in segments():
        if counts[r]>=2:
            cells.update(3*j for j in g)
    for s in cells:
        x[s] = LOW
    assert removed.isdisjoint(cells)
    assert len(removed)==80*len(rule.plan.blocks)
    totals = [sum(x[j::512]) for j in range(512)]
    check = [0]*512
    for s,v in enumerate(values):
        if s in cells:
            v = LOW
        elif s in removed:
            v = IMAGE
        elif 5712<=s<5904:
            v = 224
        check[s%512] += v
    assert check==totals
    excess = [max(0,t-BASE[kind(j)]) for j,t in enumerate(totals)]
    risk = sum(y*y for y in excess)
    assert risk<=rule.limit
    actual = sum(price(sum(values[j::512])) for j in range(512))
    assert actual<=SCALE
    return len(cells),risk,max(excess)

if __name__=="__main__":
    hashes = json.loads((HERE.parent/"reference/profiles.json").read_text())
    assert scatter_tail(6) and not scatter_tail(56)
    print("case\told_ppm\tnew_ppm\tlow_cells\tall_excess2\tall_peak\ttail_excess2\ttail_peak")
    for case in CASES:
        h,v = energy(case)
        assert h==hashes[case]["sha256"]
        count = list(map(int,Path(case+".counts").read_text().split()))
        assert len(count)==8
        before,after = [sum(f(sum(v[j::512])) for j in range(512)) for f in (previous,price)]
        assert after<before
        simple = score(v,count,ANY)
        tail = ["-","-"]
        if case in {"constant","alternating","field","scatter6"}:
            tail = score(v,count,SPAN)[1:]
        print(case,ppm(before),ppm(after),*simple,*tail,sep="\t")
