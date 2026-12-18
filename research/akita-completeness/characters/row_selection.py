from fractions import Fraction as F
from itertools import combinations, permutations
from math import comb
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"slices"))
from collisions import Q, rows, free_words

BLOCKS=(0,4,3,2,1)
SITES=range(68,109)
BAD={71,82,93,104}
RANK_LOSS=F(1,2**220)


def trim(p):
    while p and p[-1]%Q==0:
        p.pop()
    return p


def coprime(a,b):
    a,b=trim(list(a)),trim(list(b))
    while b:
        inv=pow(b[-1],-1,Q)
        while len(a)>=len(b):
            d=len(a)-len(b)
            scale=a[-1]*inv%Q
            for i,c in enumerate(b):
                a[d+i]=(a[d+i]-c*scale)%Q
            trim(a)
        a,b=b,a
    return len(a)==1


def determinant(positions,terms):
    counts=[0]*11
    for sign,exponents in terms:
        power=sum(i*j for i,j in zip(positions,exponents,strict=True))
        counts[power%11]+=sign
    return counts


def cyclic_minors():
    unit=pow(Q,1024,11)
    orbits=[sorted({start*pow(unit,i,11)%11 for i in range(5)}) for start in (1,2)]
    assert pow(unit,5,11)==1 and sorted(sum(orbits,[]))==list(range(1,11))
    count=0
    for orbit in orbits:
        terms=[]
        for perm in permutations([0,*orbit]):
            swaps=sum(a>b for i,a in enumerate(perm) for b in perm[i+1:])
            terms.append(((-1)**swaps,perm))
        assert not coprime(determinant([0,1,1,2,3,4],terms),[1]*11)
        for chosen in combinations(range(11),6):
            assert coprime(determinant(chosen,terms),[1]*11)
            count+=1
    assert count==924
    print("Frobenius order and certified Fourier minors",len(orbits[0]),count)


def layout(r):
    mid=(r-171)%512
    return [(*rows(r,b),*rows(mid,b)) for b in range(24,29)]


def choose(table,mask,late):
    cells=[i for i in range(4) if mask>>i&1]
    for chosen in combinations(range(5),BLOCKS[len(cells)]):
        labels=[table[b][i] for b in chosen for i in cells]
        assert len(labels)<=6 and all(x in SITES for x in labels)
        if len(set(labels))!=len(labels):
            continue
        if late:
            if not BAD.intersection(labels):
                return chosen
        elif len({r%11 for r in labels})==len(labels):
            return chosen
    raise AssertionError((table,mask,late))


def check_positions():
    assert {x for x in SITES if len(free_words(x))<10}==BAD
    assert all(len({(16768-256*r)%11 for r in range(k,k+11)})==11 for k in SITES)
    count=0
    selected=set()
    for r in range(512):
        table=layout(r)
        for mask in range(1,16):
            for late in (False,True):
                chosen=choose(table,mask,late)
                selected.update((b,i) for b in chosen for i in range(4) if mask>>i&1)
                count+=1
    assert count==15360
    assert any(len(set(sum((list(quad) for quad in layout(r)[:2]),[])))>6 for r in range(512))
    assert any(BAD.intersection(layout(r)[0]) for r in range(512))
    assert any(len({v%11 for row in layout(r)[:3] for v in row[::2]})<6 for r in range(512))
    print("positions checked, block/side choices used",count,len(selected))


def ranks():
    subsets=sum(comb(len(SITES),k) for k in range(1,7))
    cuts=sum((a*Q+7)//8+2*a for a in (1,1,2))
    bands=2*6*subsets*F(cuts,Q)**256
    late=F(subsets,Q**(10*2048-6*2048-6646))
    assert max(bands,late,F(1,2**4083))<RANK_LOSS
    assert 10*2048>6*2048+6646>=9*2048
    assert (Q-1)%11 and pow(Q,2048,11)!=1
    print("row subsets, common preselection rank loss exponent",subsets,-220)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    cyclic_minors()
    check_positions()
    ranks()
