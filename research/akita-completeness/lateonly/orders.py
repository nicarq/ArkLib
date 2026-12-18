from collections import Counter
from functools import cache
from itertools import combinations, product
from math import factorial
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"earlyspan"))
from family import Panels, write_instance
from slots import CUT

STARTS=(72,132)
PIVOTS=tuple(range(53,58))
LAYOUTS=tuple(tuple(s+4*i for i in range(14)) for s in (0,4,5,6,7))


def profile(blocks):
    def early(x):
        return 3*blocks[x//3]+x%3
    h=0
    for layout in LAYOUTS:
        rows=list(map(early,layout))
        assert all(rows[j]!=rows[j+1] for j in range(0,14,2))
        h=max(h,max(Counter(rows).values()))
        labels=sorted(rows)
        groups=[labels[i::5] for i in range(5)]
        assert [len(g) for g in groups]==[3,3,3,3,2]
        assert all(len(g)==len(set(g)) for g in groups)
    assert h==max(max(Counter(blocks[j::4]).values()) for j in range(4))
    return h


def head(triple):
    return tuple(range(8))+triple


def slots(dup):
    u,v=dup
    return tuple(i-11 if i<v else u-11 if i==v else i-12 for i in range(11,20))


@cache
def permanent(rows):
    @cache
    def visit(used):
        if used==255:
            return 1
        free=rows[used.bit_count()] & ~used
        n=0
        while free:
            bit=free&-free
            n+=visit(used|bit)
            free-=bit
        return n
    return visit(0)


def counts(h):
    total=0
    for t in product(range(4,8),range(8),range(8)):
        prefix=head(t)
        fixed=Counter((i%4,v) for i,v in enumerate(prefix))
        if max(fixed.values())>h:
            continue
        for pair in combinations(range(13,18),2):
            keys=slots(pair)
            mult=Counter((i%4,key) for i,key in enumerate(keys,11))
            rows=[255]*8
            for (r,key),count in mult.items():
                for v in range(8):
                    if fixed[r,v]+count>h:
                        rows[key]&=~(1<<v)
            total+=permanent(tuple(sorted(rows)))
    return total


def tags(k):
    assert 1003<=k<=1024
    columns=set()
    targets=[]
    for s,regions in zip(STARTS,[(0,2),(1,3)],strict=True):
        select=PIVOTS+tuple(s+2*i for i in range(24))
        assert min(select)>=32 and len(set(select))==29
        assert all(set(select)<=CUT[a] for a in regions)
        for x in range(24):
            c=43*x+s//6
            assert 6*c==256*x+s+2*x
            targets.append(c)
            assert all((256*r+j)//6<c for r in range(x+1)
                       for j in select[:5+x+1] if r!=x or j!=s+2*x)
            columns.update((256*x+j)//6 for j in select)
    assert len(set(targets))==48
    labels=[-1]*1024
    spare=iter(sorted(set(range(1024))-columns))
    for i,c in enumerate(sorted(targets)):
        labels[c]=2*i
        labels[next(spare)]=2*i+1
    free=iter(i for i,v in enumerate(labels) if v==-1)
    for i in range(96,k):
        labels[next(free)]=i
    assert sorted(v for v in labels if v>=0)==list(range(k))
    assert all(labels[c]%2==0 and labels[c]<96 for c in targets)
    assert not {labels[c] for c in columns}&set(range(1,96,2))
    return tuple(labels)


def witness(k,blocks):
    p=Panels(tuple(blocks),tags(k),-1,k)
    assert len(blocks)==20 and tuple(blocks[:8])==tuple(range(8))
    assert blocks[8] in range(4,8) and set(blocks[11:])==set(range(8))
    assert len(set(blocks[13:18]))==4
    assert set(p.source(c) for c in range(1408,2560))==set(range(1024))
    assert all(len(set(map(p.early,range(s,s+16))))<16 for s in (11,38))
    assert len(set(map(p.early,range(27))))==24
    return p


def controls():
    pairs={(a[i],a[i+1]) for a in LAYOUTS for i in range(0,14,2)}
    assert len(pairs)==35 and all(x%3!=y%3 for x,y in pairs)
    for r in range(4):
        assert any(set(range(r,20,4))<={x//3 for x in a if x%3==phase}
                   for a in LAYOUTS for phase in range(3))
    assert permanent((255,)*8)==factorial(8) and permanent((255,)*7+(0,))==0
    for k in range(1003,1025):
        tags(k)
    for pair in combinations(range(13,18),2):
        tail=slots(pair)
        assert set(tail)==set(range(8))
        assert [(i+11,j+11) for i,j in combinations(range(9),2) if tail[i]==tail[j]]==[pair]
    a,b,c,d=map(counts,(1,2,3,4))
    assert 0<a<b<c<d==4*8**2*10*factorial(8)
    print("Counts for layout multiplicities one to four",a,b-a,c-b,d-c)
    print("Orders per root rank, ranks, labelled inputs",d,22,22*d)
    print("Both old 16-row tests fail. All 35 pairs have distinct labels.")
    print("All 48 mask pairs isolated on both starts and five opening columns.")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    if len(sys.argv)==1:
        controls()
    else:
        k,h=int(sys.argv[1]),int(sys.argv[2])
        case=tuple(map(int,sys.argv[3]))
        assert profile(case)==h
        write_instance(witness(k,case))
