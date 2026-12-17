from functools import cache
from collections import Counter
from pathlib import Path

from charges import MIXED,FULL,SIX
from profiles import scatter_tail

RESPONSES = (*range(6),10,11)
PARTIALS = (12,13,14)
EARLY = tuple(range(16,23))
SMALL = {(i,j) for i in range(800,806) for j in range(30)}
SLICES = tuple(frozenset(j for j in range(64) if (j+4)//8==i) for i in range(9))

@cache
def footprint(b):
    if b in RESPONSES:
        pos = {p//48 for p in range(1024*b,1024*(b+1))}
        assert pos.isdisjoint(range(128,195))
        cells = {256*r+i for r in range(110) for i in pos}
    elif b in PARTIALS:
        cells = set(range(32*(b-12)*256,32*(b-11)*256))
    else:
        assert b in SIX or b in EARLY
        start = 1024*b-15808
        rows = {(start+i)//128 for i in range(1024)}
        assert rows==set(range(8*b-124,8*b-115)) and max(rows)<=108
        assert start%128==64
        cells = {256*r+i for r in rows for i in range(256)}
    assert cells.isdisjoint(range(28032,28099))
    return frozenset((j-16768)//11 for j in cells if 16768<=j<28032)

def retained(prefix,b):
    used = {j for i,j in prefix if i in footprint(b)}
    width = Counter(j//64 for j in used)
    if b not in SIX:
        return {a for a in range(10) if not width[a]}
    early = {a for a in range(4) if width[a]<=2}
    late = {a for a in range(4,10) if all(any(64*a+j not in used for j in s) for s in SLICES)}
    return early|late

def labels(prefix,model):
    return {10*b+a for b in model.plan.blocks for a in retained(prefix,b)}

def prefix_support(case):
    if case=="scatter56":
        data = [tuple(map(int,line.split())) for line in Path(case+".root").read_text().splitlines()]
        assert len({b for b,_,_ in data})==len(data)==56
        assert all(0<=k<2560 and abs(x)==1 for b,k,x in data)
        return {(b,k) for b,k,_ in data if k<640}
    if case=="scatter6":
        assert scatter_tail(6)
        return set()
    if case in {"constant","alternating","field"}:
        return set()
    assert case in {"signed","dense","single","left","right","zero"}
    assert all(tuple(map(int,s.split()[:2])) in SMALL for s in Path("root").read_text().splitlines())
    return SMALL

def layout_checks():
    assert set(FULL.plan.blocks)==set(RESPONSES+PARTIALS+EARLY+SIX)
    assert set(MIXED.plan.blocks)==set(FULL.plan.blocks)-set(range(6))
    assert all(not footprint(b) for b in (*EARLY,12,13))
    for b in FULL.plan.blocks:
        if b in RESPONSES:
            seen = lambda j: 1024*b//48<=j%256<=(1024*(b+1)-1)//48
        elif b in PARTIALS:
            seen = lambda j: (j//256)//32==b-12
        else:
            seen = lambda j: 15808+128*(j//256)<1024*(b+1) and 1024*b<15808+128*(j//256+1)
        direct = {i for i in range(1024) if any(seen(16768+11*i+t) for t in range(11))}
        assert direct==footprint(b)
    active = set().union(*(footprint(b) for b in SIX))
    avoid = set().union(*(footprint(b) for b in RESPONSES+PARTIALS))
    available = sorted(active-avoid)
    assert len(available)==89
    for b in SIX:
        by_row = [set() for _ in range(9)]
        for j in range(64):
            group = 1024*b+16*j-15808
            assert group%16==0 and group//128==(group+15)//128
            by_row[group//128-(8*b-124)].add(j)
        assert tuple(by_row)==SLICES and list(map(len,by_row))==[4]+[8]*7+[4]
    holes = {max(s) for s in SLICES}
    permitted = sorted({64*a+j for a in range(4) for j in (0,1)}|
                       {64*a+j for a in range(4,10) for j in range(64) if j not in holes})
    assert len(permitted)==338
    prefix = {(i,j) for i in available for j in permitted}
    assert len(labels(prefix,FULL))==240
    assert len(labels(SMALL,FULL))==234
    assert len(labels(SMALL,MIXED))==176
    print("Rows outside the response and partial observations",*available)
    print("Allowed prefix columns 0 through 255",*permitted[:8])
    print("Excluded offsets in each later row",*sorted(holes))
    matching = set(zip(available,permitted))
    assert len({j for _,j in matching})==len({i for i,_ in matching})==89
    assert len(labels(matching,FULL))==240
    assert all(128**(j%5)<(2**32-99)//2 for _,j in matching)
    print("Identity minor of size",len(matching),"with zero tail and 240 covered images")
    for b in SIX:
        print("Identity rows in block",b,len(set(available)&footprint(b)))
    for b in FULL.plan.blocks:
        lost = sorted(set(range(10))-retained(SMALL,b))
        print("Block",b,"T0 inputs",len(footprint(b)),"six-block omitted outputs",lost)

if __name__=="__main__":
    layout_checks()
