from collections import Counter, defaultdict
from dataclasses import dataclass
from functools import cache
from pathlib import Path
import sys

BASE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(BASE/"zerorows"))
from geometry import D, LATE, front, source, native, free_columns, visible

ROWS = frozenset(range(1024))
CUT = tuple(set(range(16,256))-set(range(64*a+14,64*a+53)) for a in range(4))


def location(x,j):
    return divmod(256*x+j-16768,11)


def touched(x,cols):
    return {location(x,j)[0] for j in cols}


def group_map(classes):
    labels = list(range(1024))
    seen = set()
    for block in classes:
        assert len(block)>1 and block<=ROWS and block.isdisjoint(seen)
        seen.update(block)
        for index in block:
            labels[index]=min(block)
    return tuple(labels)


def fixtures():
    damaged = sorted(touched(66,CUT[0]))
    assert len(damaged)==19 and {i+256 for i in damaged}==touched(77,CUT[0])
    paired = [{i,i+256} for i in damaged]+[{601,700},{802,900}]
    anchors = [location(x,0)[0] for x in LATE]
    equal = [{anchors[n],anchors[n+11]} for n in range(11)]
    equal += [{anchors[n],anchors[n+11]} for n in range(22,32)]
    return {"cluster":group_map([set(anchors[:22])]),
            "paired":group_map(paired), "overlap":group_map(equal)}


def tags(labels):
    counts=Counter(labels)
    assert len(counts)>=1003
    shared=[i for i,n in counts.items() if n>1]
    single=[i for i,n in counts.items() if n==1]
    allowed=[c for c in range(1410,2432) if visible(c).isdisjoint(D)]
    removed=set(allowed[:1024-len(counts)])
    repeated=[2433]+allowed[len(removed):len(removed)+len(shared)-1]
    assert shared and set(repeated).isdisjoint(removed)
    unit=[c for c in range(1410,2433) if c not in removed and c not in repeated]
    assert len(unit)==len(single) and 2432 in unit
    assignment=dict(zip(shared+single,repeated+unit,strict=True))
    assert len(set(assignment.values()))==len(assignment)
    assert not set(free_columns())&set(assignment.values())
    for c in repeated:
        assert visible(c).isdisjoint(D)
    return [assignment[i] for i in labels],single


@dataclass(frozen=True)
class Anchor:
    row: int
    label: int
    native_groups: frozenset
    mask_rows: tuple


@cache
def select(labels,j):
    classes=defaultdict(list)
    for x in LATE:
        i,u=location(x,j)
        classes[labels[i]].append((u,x))
    result=[]
    totals=Counter(labels)
    for key,items in classes.items():
        if totals[key]!=len(items):
            continue
        u,x=min(items)
        groups=frozenset((key,g) for _,g in native(x,j))
        assert 1<=len(groups)<=2
        result.append(Anchor(x,key,groups,tuple(r for v,r in items if v==u)))
    assert len(result)>=43-(1024-len(totals))
    return tuple(result[:17])


def order(labels,cols):
    counts=Counter(labels)
    exposures=[]
    for x in LATE:
        items=[labels[i] for i in touched(x,cols)]
        exposures.append((sum(counts[k]>1 for k in items),x,items))
    prior=set()
    defects=[]
    for i,(affected,x,items) in enumerate(sorted(exposures,reverse=True)):
        lost=len(items)-len(set(items)-prior)
        prior.update(items)
        assert lost<=affected and (i+1)*affected<=42
        defects.append(lost)
    assert sum(defects)<=21 and sum(n>10 for n in defects)<=1
    return max(defects)


def check():
    columns=set()
    for r in range(0,512,16):
        blocks=front(r)
        assert all(front(r+d)==blocks for d in range(16))
        cols=[source(r,b,i)[0] for b,_ in blocks for i in (0,1)]
        for b,i in blocks:
            j=source(r,b,i)[0]
            columns.add(j)
            assert all(10<=(c-j)%256<=245 for c in cols if c!=j)
            assert len(touched_column(j))==43
    assert len(columns)==180
    print("Low columns, complete layouts",len(columns),512//16)
    for name,labels in fixtures().items():
        assignments,single=tags(labels)
        assert len(set(assignments))==1003
        losses=[order(labels,C) for C in CUT]
        combined=0
        for r in range(0,512,16):
            cols={source(r,b,i)[0] for b,_ in front(r) for i in (0,1)}
            reads=defaultdict(set)
            for c in cols:
                for x in range(65,110):
                    for index,g in native(x,c):
                        reads[labels[index],g].add(c)
            for b,i in front(r):
                j=source(r,b,i)[0]
                anchors=select(labels,j)
                assert len(anchors)==len({a.label for a in anchors})==17
                for anchor in anchors:
                    assert all(reads[g]=={j} for g in anchor.native_groups)
                    combined+=int(len(anchor.mask_rows)>1)
        print(name,"singletons, maximum loss by region, combined anchors",len(single),losses,combined)
        if name=="paired":
            assert losses[0]==19
        if name=="overlap":
            assert combined and sum(Counter(labels)[labels[i]]==1 for i in touched_column(0))==1
        if name=="cluster":
            assert len(set(labels[i] for i in touched_column(0)))==22


def touched_column(j):
    return {location(x,j)[0] for x in LATE}


if __name__=="__main__":
    check()
