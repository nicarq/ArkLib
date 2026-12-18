from functools import cache
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import ceil, factorial, prod
from front import Q, digits, transform
from cell_moments import TRANSFER
from averages import SITE_WEIGHT, RAW_WEIGHT, PACKED_WEIGHT, TRANSFER_NORM, DENSITY, FEES, GRID, cos_bound, loss
from layout import plans

UNIT=10**26
STEP=10**8
PROFILES=((3,1),(7,1))


def rank():
    assert pow(Q,5,11)==1 and Q%11!=1
    assert all(pow(Q,d,16)!=1 for d in (1,2)) and pow(Q,4,16)==1
    assert pow(Q,20,176)==1 and all(pow(Q,d,176)!=1 for d in (1,2,4,5,10))
    assert 80*1549>=88**2*16 and 1549**40<Q**20
    assert 2*8**2<Q
    for p in (1,2,4,8):
        assert all(len({(start+256*i)%(11*p) for i in range(11)})==11 for start in range(p))
        assert (11*256)%(11*p)==0 and 30+11*p<=256
    for pos in range(512):
        early,late=plans(pos)
        assert min(early)>=15 and max(late)==28
        rows=[(1024*b+pos+i-15808)//128 for b in late for i in (0,512)]
        assert min(rows)>=68 and max(rows)<=108
        assert rows==[rows[0]+4*i for i in range(10)]
    print("orders mod 16 and 11, joint order, norm exponent, consecutive late products",4,5,20,40,10)


def decay(x,upper):
    n=2**32
    assert 0<=x<n
    if upper:
        value=ceil(F(UNIT*n,n+x))
    else:
        value=int(F(UNIT*(n-x),n))
    for _ in range(32):
        value=(value*value+(UNIT-1 if upper else 0))//UNIT
    return F(value,UNIT)


@cache
def spectrum(power):
    samples=[[(z,2*(2*digits(z)[1]**2-43)**power) for z in range(p,256,2)] for p in (0,1)]
    dc=F(sum(v for _,v in samples[0]),256*2**power)
    assert all(F(sum(v for _,v in s),256*2**power)==dc for s in samples)
    assert all(sum(v*(-1)**i for i,(_,v) in enumerate(s))==0 for s in samples)
    values=[dc]
    for group in ((1,),(2,),(3,),range(4,61),range(61,64)):
        amplitude=sum(max(transform(s,k)[0] for s in samples)*2 for k in group)/2**power
        values.append(F(ceil(amplitude*STEP),STEP))
    return tuple(values)


@cache
def shapes(labels):
    if not labels:
        return {()}
    a,*tail=labels
    out=set()
    for rest in shapes(tuple(tail)):
        for i in (1,2):
            out.add(tuple(sorted((a,)*i+rest)))
    for j,b in enumerate(tail):
        pair=(a+b,)+((abs(a-b),) if a!=b else ())
        for rest in shapes(tuple(tail[:j]+tail[j+1:])):
            out.add(tuple(sorted(pair+rest)))
    return out


@cache
def convolution(t,coeffs):
    if not coeffs:
        return tuple(int(UNIT*decay(t*loss(k),True)) for k in range(128))
    previous=convolution(t,coeffs[1:])
    return tuple(sum(previous[(k+coeffs[0]*j)%128] for j in range(16)) for k in range(128))


@cache
def rate(t,coeffs):
    value=F(max(convolution(t,coeffs)),UNIT*16**len(coeffs))
    lo,hi=0,STEP
    while hi-lo>1:
        mid=(lo+hi)//2
        if value<=decay(t*F(mid,STEP),False):
            lo=mid
        else:
            hi=mid
    assert value<=decay(t*F(lo,STEP),False)
    return F(lo,STEP)


@cache
def large_rate(t):
    return min(rate(t,(k,)) for k in range(4,65))


@cache
def block_loss(labels,h):
    t=4*len(labels)*h*SITE_WEIGHT
    if max(labels)>=4:
        edge=labels.count(5)
        skipped=0 if 4 in labels or edge%2 else 32*(edge-1)
        assert 0<=skipped<=96
        return large_rate(t)*(RAW_WEIGHT-skipped*SITE_WEIGHT)
    weight=sum(k*k for k in labels)
    values=[]
    for c in shapes(labels):
        squares=sum(k*k for k in c)
        assert weight<=squares<=2*weight
        values.append(rate(t,c)/squares)
    return min(values)*weight*PACKED_WEIGHT


def envelope(labels,early,late):
    if not labels:
        return F(1)
    x=7*block_loss(labels,early)+5*block_loss(labels,late)
    return TRANSFER_NORM*decay(x,True)


@cache
def moment(n,early,late,order=2):
    weights=(0,448,832,1600,3136)
    bound=F(0)
    for count in range(1,n+1):
        for powers in combinations_with_replacement(range(1,n+1),count):
            if sum(powers)!=n:
                continue
            mult=factorial(n)//prod(factorial(x) for x in powers)
            mult//=prod(factorial(powers.count(x)) for x in set(powers))
            for buckets in product(range(6),repeat=count):
                mass=mult*prod(weights[p]*spectrum(p)[k] for p,k in zip(powers,buckets,strict=True))
                if not mass:
                    continue
                labels=tuple(sorted(k for k in buckets if k))
                bound+=mass*envelope(labels,early*F(order,2),late*F(order,2))
    return ceil(bound)


def support():
    assert TRANSFER*DENSITY<=TRANSFER_NORM**2
    for k,f in enumerate(FEES):
        assert 0<=f<=100000 and (100000-f)*GRID>=100000*cos_bound(2*k)[1]
    distance=lambda k:min(k%128,(-k)%128)
    for k in range(4,61):
        for j in range(1,64):
            assert max(distance(k+j),distance(k-j))>=4
    assert distance(63+63)<4 and distance(63-63)<4
    for k in range(61,64):
        assert all(distance(k+j)>=4 for j in range(-3,4))
    partners={(k+16*j,k+64+16*(4-j)) for k in range(16) for j in (1,2,3)}
    partners|={(b,a) for a,b in partners}
    counts=[sum((i,(i+lag)%128) in partners for i in range(128)) for lag in range(128)]
    assert max(counts)==32 and sum(counts)==96
    print("maximum shared shifts, exceptional pair",max(counts),63)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    rank()
    support()
    for n in range(1,5):
        print("power, six spectral masses scaled by 10^8",n,*(int(x*STEP) for x in spectrum(n)))
    for h,l in PROFILES:
        values=[moment(n,h,l) for n in range(1,5)]
        high=[moment(n,h,l,F(8,n)) for n in range(1,5)]
        assert all(x<=y for x,y in zip(values,high,strict=True))
        print("multiplicities and four second norms",h,l,*values)
        print("outer norms at 8, 4, 8/3, 2",*high)
        print("first at 8/3",moment(1,h,l,F(8,3)))
    print("directed site comparisons",rate.cache_info().currsize)
