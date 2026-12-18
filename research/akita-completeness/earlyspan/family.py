from collections import Counter
from dataclasses import dataclass
from functools import cache
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"freerows"))
from locality import low_indices

STARTS=(18,132)
REORDER={8:{10:5},15:{15:4,16:5,17:6,18:7,19:8},16:{16:4},17:{17:4},18:{18:2,19:3},19:{19:3}}


@dataclass(frozen=True)
class Panels:
    blocks: tuple
    tags: tuple
    mark: int
    rank: int

    def source(self,c):
        return 128*self.blocks[c//128]+c%128

    def early(self,x):
        return 3*self.blocks[x//3]+x%3


def targets(n):
    return sorted(43*x+s//6 for s in STARTS for x in range(3*n))


@cache
def square(c):
    s=next(t for t in STARTS if (c-t//6)%43==0)
    r=(c-s//6)//43
    return frozenset((256*x+s+2*y)//6 for x in range(r+1) for y in range(r+1))


def design(n,k,twist=False,marked=False):
    assert 8<=n<=20 and 1003<=k<=1024
    blocks=[i%n for i in range(20)]
    if twist:
        for i,v in REORDER[n].items():
            blocks[i]=v
    tail={128*t+j for t in blocks[11:] for j in range(128)}
    goals=targets(n)
    tags=[-1]*(128*n)
    used=set(goals)
    for i in reversed(range(len(goals))):
        c=goals[i]
        tags[c]=2*i
        spare=iter(sorted(tail-used-square(c)))
        for label in ([2*i+1] if c in tail else [2*i+1,2*i]):
            pos=next(spare)
            used.add(pos)
            tags[pos]=label
    free=iter(c for c in sorted(tail) if tags[c]==-1)
    for i in range(2*len(goals),k):
        tags[next(free)]=i
    mark=128*6 if marked else -1
    if marked:
        assert mark not in tail and tags[mark]==-1 and n==14
    return Panels(tuple(blocks),tuple(tags),mark,k)


def dependence(k,i):
    assert k<=i<1024
    if i==1012 and k==1003:
        indices=sorted(low_indices(0)&set(range(k)))[:31]
    elif i==k:
        indices=list(range(k))
    else:
        indices=list(range(2*(i-k)+1))
    coeffs={j:1 if t%2==0 else -1 for t,j in enumerate(indices)}
    if not len(indices)%2:
        coeffs[indices[0]]=2
    assert sum(coeffs.values())==1 and max(abs(v) for v in coeffs.values())<=2
    return coeffs


def rotations(i):
    return frozenset((i+d)%64 for d in (0,1,3+i//64))


def multiplicity(rows):
    runs=(rows[:6],rows[6:12],rows[12:])
    assert all(len(set(g))==len(g) for g in runs)
    labels=sorted(rows)
    groups=[labels[i::3] for i in range(3)]
    assert list(map(len,groups))==[5,5,4]
    assert all(len(set(g))==len(g) for g in groups)
    return max(Counter(rows).values())


def test(p):
    n=len(p.tags)//128
    assert list(p.blocks[:n])==list(range(n))
    assert set(p.blocks)==set(p.blocks[11:]) or n>9
    for start in (11,38):
        assert len(set(map(p.early,range(start,start+16))))==16
    assert len(set(map(p.early,range(60))))==3*n
    tail={p.source(c) for c in range(1408,2560)}
    assert {p.tags[c] for c in tail if p.tags[c]>=0}==set(range(p.rank))
    if len(tail)>p.rank:
        assert any(p.tags[c]==-1 for c in tail)
    else:
        assert len(tail)==p.rank==1024
    assert p.mark not in tail
    if p.mark!=-1:
        assert p.tags[p.mark]==-1
    points=targets(n)
    assert len(set(points))==6*n
    for i,c in enumerate(points):
        assert p.tags[c]==2*i
        assert p.source(c)==c
        assert (2*i)//64==(2*i+1)//64
        used=square(c)
        assert max(used)==c
        assert all(p.tags[b] not in (2*i,2*i+1) for b in used-{c})
    copies=max(multiplicity([p.early(s+4*i) for i in range(14)]) for s in (0,4,5,6,7))
    assert copies<=3
    return copies


def write_instance(p):
    print(p.rank,len(p.tags),p.mark)
    print(*p.blocks)
    print(*p.tags)
    for i in range(p.rank,1024):
        row=dependence(p.rank,i)
        print(len(row),*(entry for pair in row.items() for entry in pair))


def check():
    assert len({rotations(i) for i in range(1024)})==1024
    assert all(len(rotations(i))==3 for i in range(1024))
    assert 2*sum(128**j for j in range(5))<(2**32-99)//2
    assert 3*2*1024+3*2*(1+2*21)<3*8**5
    old=set(range(11,27))|set(range(38,54))
    for n in range(8,21):
        for twist in ([False,True] if n in REORDER else [False]):
            for k in range(1003,1025):
                p=design(n,k,twist)
                copies=test(p)
            both=len(set(map(p.early,old)))
            if n<=14 or twist:
                assert both<32 or copies>1
            print("Templates, reorder, ranks, copies, distinct rows in old test",3*n,int(twist),22,copies,both)
    for k in range(1003,1025):
        test(design(14,k,False,True))
        if k<1024:
            assert len(dependence(k,k))==k
        for i in range(k+1,1024):
            dependence(k,i)
    witness=dependence(1003,1012)
    assert len(witness)==31 and set(witness)|{1012}<=low_indices(0)
    assert len(low_indices(0))==344
    print("All 1024 rows different per column. All layouts split into runs of 6, 6 and 2 distinct labels.")
    print("Additional cases include six changes of order and a column requiring polynomial repair.")
    print("Layout zero reads all 32 terms of one relation. No pair of these input rows is equal.")


if __name__=="__main__":
    if len(sys.argv)==1:
        check()
    else:
        n,k,twist,marked=map(int,sys.argv[1:])
        p=design(n,k,twist,marked)
        test(p)
        write_instance(p)
