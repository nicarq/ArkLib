from collections import Counter
from itertools import combinations,product
from math import comb
from digit_law import F, UNIT, SIGN, parity_coefficient, multiply, enumerator, MASKS
from collisions import binary_rank, pack_basis, cyclic, masses, valuation


def parity_checks():
    basis=list(pack_basis())
    coords=set(range(16))|set(range(64,80))
    direct=[1<<k for k in coords]
    direct.extend((1<<(16*j+i))|(1<<(128-16*j+i)) for j in (1,2,3) for i in range(16))
    assert len(set().union(*({k for k in range(128) if x>>k&1} for x in direct)))==128
    assert binary_rank(direct+basis)==binary_rank(basis)==80
    pairs=[(1<<i)|(1<<(64+i)) for i in range(64)]
    checks=pairs[:16]+[pairs[16+i]|pairs[48+i] for i in range(16)]
    half=[cyclic(x,(0,64)) for x in basis]
    assert binary_rank(half)==binary_rank(half+checks)==binary_rank(checks)==32
    for i in range(128):
        translated=[cyclic(x,(i,(i+64)%128)) for x in basis]
        assert binary_rank(translated+[cyclic(x,(i,)) for x in checks])==32
    for size in (1,2,4):
        step=128//size
        pattern=tuple(range(0,128,step))
        assert valuation(pattern)==128-step
        cols=[cyclic(1<<i,pattern) for i in range(128)]
        assert binary_rank(cols)==step
        assert all(cols[i]==cols[i%step] for i in range(128))
    print("packing checks, all half-turn translations, three repeated-root kernels")


def small_enumerators():
    for n in (4,8,12):
        weight=n//4
        masks=[sum(1<<i for i in s) for s in combinations(range(n),weight)]
        pairs=Counter(x^y for x in masks for y in masks)
        diff=masses(n,weight)
        for width in (1,2,4):
            block=[comb(width,k) if k%2==0 else 0 for k in range(width+1)]
            poly=[1]
            for _ in range(n//width):
                poly=multiply(poly,block)
            counted=sum(poly[2*i]*v for i,v in enumerate(diff))
            checks=[sum(1<<(k+j*(n//width)) for j in range(width)) for k in range(n//width)]
            actual=sum(c for x,c in pairs.items() if all((x&y).bit_count()%2==0 for y in checks))
            assert actual==counted
    assert enumerator(0,0,0)==F(comb(128,31),MASKS**2)
    assert enumerator(0,0,0)>F(1,MASKS)
    print("ordered support differences matched by enumeration on 4, 8 and 12 sites")


def coefficients():
    weights=[1,2,1,2]
    signed=Counter()
    for values in product(range(-8,8),repeat=4):
        energy=sum(w*(2*x*x-43) for w,x in zip(weights,values,strict=True))
        bits=sum((x%2)<<i for i,x in enumerate(values))
        for t in range(1,5):
            signed[t,bits]+=energy**t
    for t in range(1,5):
        for j in range(1,16):
            exact=sum(a*(-1)**((i&j).bit_count()) for (k,i),a in signed.items() if k==t)
            expected=0
            for places in product(range(4),repeat=t):
                y=F(1)
                for i,w in enumerate(weights):
                    d=places.count(i)
                    y*=w**d*(SIGN if j>>i&1 else UNIT)[d]
                expected+=y
            assert F(exact,2**t*16**4)==expected
            assert 0<=expected<=parity_coefficient(t,j.bit_count())
    print("60 parity coefficients checked against all 65536 four-digit vectors")


def overlap():
    for a,b in product(range(16),repeat=2):
        for d in (4,8,16):
            if not (a+b)%d and not (a-b)%d:
                assert not (2*a)%d and not (2*b)%d
    assert (2+2)%4==0 and (2-2)%4==0 and 2%4
    roots=(1,1j,-1,-1j)
    for k in range(4):
        joint=sum(abs(sum(roots[(x*y+k*y)%4] for y in range(4)))**2
                  for x in range(4))
        assert joint==16
    same=sum(abs(sum(roots[(x*y-x*y)%4] for y in range(4)))**2 for x in range(4))
    assert same==64 and same>joint
    print("negative controls for cancelling two modulo four and reusing a hidden digit")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    parity_checks()
    small_enumerators()
    coefficients()
    overlap()
