from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import ceil, comb, prod
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "partialrank"))
from estimate import prices
from carried_modes import (
    DENSITY, PACKED_WEIGHT, RAW_WEIGHT, SITE_WEIGHT, STEP, TRANSFER, TRANSFER_NORM,
    UNIT, block_loss, decay, loss, rate, shapes, spectrum, support,
)

WEIGHTS = (0,448,832,1600,3136)
ROUND = 10**12


@cache
def kernel_convolution(t,coeffs):
    if not coeffs:
        return tuple(int(UNIT*decay(t*loss(i)*(2-loss(i))/2,True)) for i in range(128))
    values = kernel_convolution(t,coeffs[1:])
    return tuple(sum(values[(s+coeffs[0]*x)%128] for x in range(16)) for s in range(128))


@cache
def kernel_rate(t,coeffs):
    mass = F(max(kernel_convolution(t,coeffs)),UNIT*16**len(coeffs))
    lo,hi = 0,STEP
    while hi-lo>1:
        mid = (hi+lo)//2
        if mass<=decay(t*F(mid,STEP),False):
            lo = mid
        else:
            hi = mid
    assert mass<=decay(t*F(lo,STEP),False)
    return F(lo,STEP)


@cache
def one_rate(m,t,kernel):
    single = kernel_rate if kernel else rate
    values = [(2*m-sum(x*x for x in c),single(t,c)) for c in shapes((1,)*m)]
    assert all(0<=n<=m for n,_ in values)
    slopes = {F(0)} | {(y-x)/(i-j) for i,x in values for j,y in values if j<i and x<y}
    def line(b):
        a = min(y+b*i for i,y in values)
        return a*RAW_WEIGHT-32*m*SITE_WEIGHT*b,a,b
    fee,a,b = max(map(line,slopes))
    assert all(a-b*i<=v for i,v in values) and b>=0
    assert fee>=min(y/(2*m-i) for i,y in values)*m*PACKED_WEIGHT
    return fee


@cache
def kernel_large(t):
    return min(kernel_rate(t,(k,)) for k in range(4,65))


@cache
def fee(labels,h,p,kernel):
    if not labels:
        return F(0)
    t = 2*len(labels)*h*p*SITE_WEIGHT
    if max(labels)==1:
        return one_rate(len(labels),t,kernel)
    if not kernel:
        return block_loss(labels,h*p/2)
    if max(labels)>=4:
        edge = labels.count(5)
        omit = 0 if 4 in labels or edge%2 else 32*(edge-1)
        assert 0<=omit<=96
        return kernel_large(t)*(RAW_WEIGHT-omit*SITE_WEIGHT)
    cost = min(kernel_rate(t,c)/sum(x*x for x in c) for c in shapes(labels))
    return cost*sum(x*x for x in labels)*PACKED_WEIGHT


@cache
def partitions(n):
    if not n:
        return ((),)
    rows = []
    for sizes in partitions(n-1):
        rows.append(sizes+(1,))
        for i,v in enumerate(sizes):
            rows.append(sizes[:i]+(v+1,)+sizes[i+1:])
    return tuple(rows)


@cache
def index_probability(sizes,r):
    total = 0
    for weights in product((1,2),repeat=len(sizes)):
        a = weights.count(1)
        b = len(weights)-a
        ways = prod(32-j for j in range(a))*prod(96-j for j in range(b))
        total += ways*prod(x**(r*n) for x,n in zip(weights,sizes,strict=True))
    return F(total,(32+96*2**r)**sum(sizes))


@cache
def signed_groups(n,r,k):
    masses = Counter()
    for sizes in partitions(n):
        prob = index_probability(sizes,r)
        if k>=4:
            masses[(k,)*n if len(sizes)==n else ()] += prob
            continue
        for signs in product(*(range(m+1) for m in sizes)):
            sites = tuple(zip(sizes,signs,strict=True))
            labs = tuple(sorted(min(4,k*abs(m-2*u)) for m,u in sites if m!=2*u))
            masses[labs] += prob*F(prod(comb(m,u) for m,u in sites),2**n)
    assert sum(masses.values())==1
    return masses


@cache
def side(n,r,k,p,active):
    return sum(prob*decay(active*fee(labels,active,p,True),True)
               for labels,prob in signed_groups(n,r,k).items())


def upward(value,n):
    target = ceil(value*ROUND**n)
    lo,hi = 0,ROUND
    while lo<hi:
        mid = (lo+hi)//2
        if mid**n<target:
            lo = mid+1
        else:
            hi = mid
    assert (lo-1)**n<target<=lo**n
    return F(lo,ROUND)


@cache
def factor(m,r,k,p,active):
    if not active:
        return F(1)
    if m==1:
        return decay(active*fee((k,),active,p,False),True)
    if m==3:
        return upward(side(2,r,k,p,active)*side(4,r,k,p,active),6)
    return upward(side(m,r,k,p,active),m)


@cache
def envelope(terms,p,left,right):
    labels = tuple(k for k,_ in terms)
    if not labels:
        return F(1)
    late = decay(5*fee(labels,1,p,False),True)
    early = prod((factor(len(terms),r,k,p,left)+factor(len(terms),r,k,p,right))/2
                 for k,r in terms)
    return TRANSFER_NORM*late*early


@cache
def expansion(n):
    masses = Counter()
    for sizes in partitions(n):
        for buckets in product(range(6),repeat=len(sizes)):
            entries = tuple(zip(buckets,sizes,strict=True))
            mass = prod(WEIGHTS[r]*spectrum(r)[k] for k,r in entries)
            if mass:
                masses[tuple(sorted((k,r) for k,r in entries if k))] += mass
    return masses


@cache
def moment(n,p,left=7,right=7):
    assert p>=2 and 0<=left<=7 and 0<=right<=7
    return ceil(sum(mass*envelope(terms,p,left,right) for terms,mass in expansion(n).items()))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    assert TRANSFER*DENSITY<=TRANSFER_NORM**2
    support()
    print("Actual site weights",RAW_WEIGHT,SITE_WEIGHT,"squared density ceiling",TRANSFER_NORM**2)
    for n in (1,2,3,4):
        print("Moment, set partitions and weighted terms",n,len(partitions(n)),len(expansion(n)))
    for left,right in [(7,7),(6,7),(6,6),(5,5),(4,4),(3,3),(0,0)]:
        print("Active rows on each side, four outer norms, first at 2 and 8/3, second at 2",
              left,right,*(moment(n,F(8,n),left,right) for n in (1,2,3,4)),
              moment(1,F(2),left,right),moment(1,F(8,3),left,right),moment(2,F(2),left,right))
    print("Direct kernel site comparisons",kernel_rate.cache_info().currsize)
