from fractions import Fraction as F
from functools import cache
from math import ceil, comb, isqrt
from front import CELL, D, SPLIT, TRANSFER, raw_inputs, tail
from carried_modes import moment, plans
from digit_law import ordinary, parity, M2, M3, M4, DENSITY

CASES=((3,11),(3,3),(7,11))
RAW=41000000
UNIT=10**6


def root(x,n=2):
    z=ceil(x*UNIT**n)
    assert z>0 and n in (2,4)
    v=isqrt(z-1)
    if n==4:
        v=isqrt(v)
    y=F(v+1,UNIT)
    assert (y-F(1,UNIT))**n<x<=y**n
    return y


@cache
def mixed(n):
    shift=60*CELL*D
    assert F(3*448*16**2*3840**2,126976)+shift<RAW
    e=F(0)
    for t in range(1,n+1):
        for m in range(n-t+1):
            power=n-t-m
            e+=comb(n,t)*comb(n-t,m)*RAW**power*(ordinary(t,m)+parity(t,m))
    return e*root(TRANSFER*DENSITY)


def placement(j):
    high=171*(j-2)%512
    mid=171*(j-1)%512
    early,late=plans(mid)
    moved=high<448 and min(early)>SPLIT
    extra=1 if moved else 2 if high<448 else 0
    first=set(range(SPLIT+int(moved)))|{29}
    assert first.isdisjoint(early) and first.isdisjoint(late)
    openings=[b for b in range(30) for i in (0,512) if 12288<=1024*b+high+i<15808]
    assert sum(b in first for b in openings)==6+int(extra==1)
    assert sum(b not in first for b in openings)==int(extra==2)
    assert all(15808<=1024*b+high+i<29696 or b==SPLIT and i==0
               for b in set(range(30))-first for i in (0,512))
    return extra,tail(high)+tail(high+512)


@cache
def joint(profile,h,extra,suffix):
    a,b,d=raw_inputs(h,profile==7,extra,suffix)
    z=a+b
    v=root(b*b+2*a*b)
    first,second,third,fourth=[moment(n,profile,1,F(8,n)) for n in range(1,5)]
    m=root(fourth,4)
    u=root(second)
    mixed_product=u*a+2*m*v
    c31=min(third*a+2*m**3*v,m**2*mixed_product)
    c22=mixed_product**2
    c13=min(4*z*z*mixed_product,4*first*a**3+4*v*(mixed_product*z+u*a*(z+a)))
    f=fourth+4*c31+6*c22+4*c13+16*z**4
    e=moment(2,profile,1)
    s=e+2*(moment(1,profile,1,F(8,3))*a+root(e)*v)+z*z
    f=(root(f,4)+d)**4
    s=(root(s)+d)**2
    mu=moment(1,profile,1)+d
    return (ceil(mu+mixed(1)),ceil(M2+s+mixed(2)),
            ceil(M4+6*M2*s+4*M3*mu+f+mixed(4)))


def complete(values,opening):
    mu,s,f=values
    if not opening:
        return f
    n=157353
    return ceil(f+F(4,1000)*root(f,4)**3+6*n*s+8*n*397*mu+3*n**2)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    from collections import Counter
    assert (M2,M3,M4)==(314704,8241600,296808632440)
    assert mixed(1)<1 and mixed(2)<1 and mixed(4)<30000
    print("mixed errors rounded up at 1, 2, 4",*(ceil(mixed(n)) for n in (1,2,4)))
    counts=Counter(placement(j) for j in range(512))
    assert sum(counts.values())==512 and {e for e,_ in counts}=={0,1,2}
    print("opening group, suffix and multiplicity",sorted(counts.items()))
    for case in CASES:
        rows=[joint(*case,*kind) for kind in counts]
        print("profile, usable rows, maximum mean bound, second, fourth",*case,*map(max,zip(*rows)))
