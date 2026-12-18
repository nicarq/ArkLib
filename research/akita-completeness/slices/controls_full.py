from fractions import Fraction as F
from itertools import combinations
from math import comb
from hits import actual, hyper, SLICES, MASS, UNIFORM


def parity():
    for m in range(65):
        total = 0
        for n,k,_ in SLICES:
            total+=max(abs(sum((-1)**j*comb(h,j)*comb(n-h,k-j) for j in range(k+1)))
                       for h in range(max(0,n-128+m),min(m,n)+1))
        assert total*5**max(0,m-2)<=MASS*4**max(0,m-2)
    assert F(3*832**2+448**4*F(4,5)**190,16)<129793
    assert F(129793,96**2)<15
    assert (33000-31617-15)**2*96**2>4*31617*129793
    print("65 parity bounds, fourth moment below 129793, adjusted variance below 33000 at 31617")


def translation(n):
    found=set()
    for i in range(2):
        for a in range(1,n//4+1):
            for b in range(2*a,n-2*a+1):
                for c in range(b+a,n-a+1):
                    for j in range(i,n,2):
                        found.add(tuple(sorted((j+x)%n for x in (0,a,b,c))))
    assert found==set(combinations(range(n),4))


def independent_hit_count(slots):
    from functools import lru_cache
    @lru_cache(None)
    def rec(n,k,limit):
        if not limit or k<0 or k>n:
            return (0,)*32
        if limit==comb(n,k):
            count=sum(j<n for j in slots)
            return tuple(comb(count,i)*comb(n-count,k-i) if i<=k else 0 for i in range(32))
        cut=comb(n-1,k)
        left=rec(n-1,k,min(cut,limit))
        right=rec(n-1,k-1,max(0,limit-cut))
        if n-1 in slots:
            assert not right[-1]
            right=(0,)+right[:-1]
        return tuple(x+y for x,y in zip(left,right,strict=True))
    return rec(128,31,MASS)


def controls():
    for n in (4,6,8,10,12,16,24):
        translation(n)
    print("quadruple orbits checked on seven small even lengths")
    for prefix in range(124):
        for edge in range(4):
            for high in range(2):
                slots=set(range(prefix))|set(range(123,123+edge))
                if high:
                    slots.add(126)
                assert tuple(actual(prefix,edge,high))==independent_hit_count(slots)
    print("independent colex recursion",124*4*2,"laws")
    x=actual(35,0,0)
    y=hyper(35)
    bad=[k for k in range(32) if sum(x[k:])*UNIFORM>sum(y[k:])*MASS]
    assert bad
    print("simple tail comparison fails at 35 active slots for thresholds",*bad)
    assert any(2*sum(actual(m,0,1)[i:])*UNIFORM >
               (sum(hyper(m)[i:])+sum(hyper(m+1)[i:]))*MASS
               for m in range(30,32) for i in range(1,32))
    assert sum((F(1),F(1,2),F(1,10),F(1,10),F(1,10)))==F(18,10)
    print("negative control for a one-half deletion without a cost comparison")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    parity()
    controls()
