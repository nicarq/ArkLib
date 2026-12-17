from collections import Counter
from itertools import combinations
from fixture import Q,CHAIN,verify,rotation


def reduced(rows):
    pivots={}
    for v in rows:
        w=[a%Q for a in v]
        for i in sorted(pivots):
            if w[i]:
                w=[(a-w[i]*b)%Q for a,b in zip(w,pivots[i],strict=True)]
        if any(w):
            i=next(j for j,a in enumerate(w) if a)
            u=pow(w[i],-1,Q)
            w=[a*u%Q for a in w]
            for j,z in list(pivots.items()):
                if z[i]:
                    pivots[j]=[(a-z[i]*b)%Q for a,b in zip(z,w,strict=True)]
            pivots[i]=w
    return [pivots[k] for k in sorted(pivots)]


def classify(rows):
    n=len(rows)
    space=reduced(zip(*rows))
    if not space or len(set(rows))<n or not all(any(r) for r in rows):
        return "missing"
    for v in space:
        if sum(bool(x) for x in v)==1:
            return "axis"
    for v in space:
        idx=[i for i,x in enumerate(v) if x]
        if len(idx)!=2:
            continue
        i,j=idx
        assert v[i]==1 and v[j]!=0
        assert len(reduced([*space,v]))==len(space)
        if v[j] not in (1,Q-1):
            return "scale"
        if all((x+y)%Q==0 for x,y in zip(rows[i],rows[j],strict=True)):
            assert v[j]==Q-1
            return "opposite"
        assert len(reduced([rows[i],rows[j]]))==2
        return "offset"
    for i,j in combinations(range(n),2):
        keep=[r for k,r in enumerate(rows) if k!=i and k!=j]
        if len(reduced(keep))<len(space):
            return "other pair"
    return "missing"


def coverage(forms):
    return Counter(classify([v for j,v in enumerate(forms) if s>>j&1])
                   for s in range(1,1<<len(forms)))


def report():
    for case in ("single","chain","shifted","rotating"):
        verify(case)
    exceptions=Counter()
    labels=set()
    for s in range(59,128):
        row=[rotation(b,s) for b in range(8)]
        assert len(set(row))==7 and not labels.intersection(row)
        labels.update(row)
        pairs=[(i,j) for i,j in combinations(range(8),2) if row[i]==row[j]]
        assert len(pairs)==1
        exceptions.update(pairs)
    assert len(labels)==483 and len(exceptions)==28 and max(exceptions.values())==3
    print("rotating duplicate pairs",len(exceptions),"minimum positions per linear test",69-max(exceptions.values()))
    assert len(reduced(CHAIN))==4
    hist=coverage(CHAIN)
    assert not hist["missing"] and not hist["other pair"]
    print("chain",dict(hist))
    assert all(any((x+y)%Q for x,y in zip(a,b,strict=True)) for a,b in combinations(CHAIN,2))
    offsets=tuple(1 if i<7 else -1 for i in range(8))
    common=tuple(v+(h,) for v,h in zip(CHAIN,offsets,strict=True))
    assert len(reduced(common))==5
    for i in range(4):
        row=tuple((a+b-c if i<3 else -2*a-c)
                  for a,b,c in zip(common[i],common[(i+1)%4],common[i+4],strict=True))
        assert row==(0,0,0,0,1 if i<3 else -1)
    print("common setup coordinate recovered at each position, independent residual rank",len(reduced(CHAIN)))
    signed=tuple(tuple((-1 if i%2 else 1)*int(i//2==j) for j in range(4)) for i in range(8))
    hist=coverage(signed)
    assert hist["opposite"] and not hist["missing"]
    print("four sign pairs",dict(hist))
    different=set()
    totals=Counter()
    for s in range(59,128):
        a=tuple(pow(s+1,j+1,Q) for j in range(7))
        forms=tuple(tuple(int(i==j) for j in range(7)) for i in range(7))+(a,)
        different.add(a)
        assert len(reduced(forms))==7
        totals.update(coverage(forms))
    assert len(different)==69 and totals["missing"]==0 and sum(totals.values())==69*255
    print("69 different hyperplanes",dict(totals))
    rank_one=tuple((j+1,) for j in range(8))
    assert classify(rank_one)=="missing"
    assert classify(((1,),(1,)))=="missing"
    assert classify(((1,),(0,)))=="missing"
    assert len(reduced([[1+(i==j) for j in range(8)] for i in range(8)]))==8
    assert len(reduced([[1+(i==j) for j in range(8)] for i in range(7)]))==7
    print("rejected rank-one line, duplicate, zero, and one missing direction")
    assert (69*8*10,8*8*10)==(5520,640)
    print("single-image low-plane rank at most 640 versus 2048 required")


if __name__=="__main__":
    report()
