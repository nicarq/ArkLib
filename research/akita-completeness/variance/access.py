from collections import defaultdict
from itertools import combinations
from pathlib import Path

Q=2**32-99
I=983270775

def images(name):
    rows=defaultdict(dict)
    for line in Path(name+".free").read_text().splitlines():
        b,a,j=map(int,line.split())
        assert 0<=b<30 and 0<=a<10 and 0<=j<1024 and b not in rows[a]
        rows[a][b]=j
    return rows

def coefficient(u,v,k):
    return sum(u[i]*v[k-i] for i in range(k+1))-sum(u[i]*v[128+k-i] for i in range(k+1,128))

def certify(data,rows):
    assert I*I%Q==Q-1
    def slot(b,j):
        start=(1024*b+j)*128
        return data[start:start+128]
    def signs(b,c,i,j):
        x,y,z,w=slot(b,i),slot(c,j),slot(b,j),slot(c,i)
        if not any(y) and not any(z):
            return set()
        def minor(k):
            return coefficient(x,y,k)-coefficient(z,w,k)
        result=set()
        for k in range(64):
            p,q=minor(k),minor(k+64)
            for s in (-1,1):
                if (p+s*I*q)%Q:
                    result.add(s)
            if len(result)==2:
                break
        return result
    gaps=set()
    checks=[]
    for a,pivots in sorted(rows.items()):
        eligible=sorted({16*(i//16)+k for i in pivots.values() for k in range(16)})
        for b,i in pivots.items():
            assert any(slot(b,i))
        for b,c in combinations(sorted(pivots),2):
            i=pivots[b]
            proof={}
            for j in [pivots[c],*eligible]:
                if j==i:
                    continue
                for s in signs(b,c,i,j):
                    proof.setdefault(s,j)
                if len(proof)==2:
                    break
            if len(proof)<2:
                gaps.add((10*b+a,10*c+a))
            checks.append((a,b,c,i,proof.get(-1,-1),proof.get(1,-1)))
    return gaps,checks

def contacts(rows,gaps):
    cols=[set() for _ in range(512)]
    for a,pivots in rows.items():
        for b in pivots:
            u=10*b+a
            for d in range(8):
                cols[(3312+8*u+d)%512].add(u)
    for col in cols:
        assert len({u%10 for u in col})==len(col)<=5
    common=[]
    uncertain=[]
    for j,k in combinations(range(512),2):
        left,right=cols[j],cols[k]
        if left & right:
            common.append((j,k))
        if any((min(u,v),max(u,v)) in gaps for u in left for v in right):
            uncertain.append((j,k))
    assert not set(common).intersection(uncertain)
    return cols,common,uncertain

def layout(name,raw):
    rows=images(name)
    data=memoryview(raw).cast("b")
    assert len(data)==30*1024*128 and max(data)<=16 and min(data)>=-16
    gaps,checks=certify(data,rows)
    with open(name+".minorpairs","w") as f:
        for line in checks:
            print(*line,file=f)
    cols,common,edges=contacts(rows,gaps)
    return cols,common,edges,len(checks),len(gaps)
