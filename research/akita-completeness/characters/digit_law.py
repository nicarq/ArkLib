from functools import cache
from itertools import product
from math import ceil, factorial, prod, comb

from row_selection import F, RANK_LOSS, BLOCKS, ROOT
from collisions import MASKS, TRANSFER, DENSITY, rank, histogram, collision, sqrt_upper, masses
import sys
sys.path.insert(0,str(ROOT/"residue"))
from verify import digits, transform

W=448
LOW=43
MIDDLE=69
TARGET=(0,F(1,10**16),F(1,10**8),1,10**9)
EXCEPTION=F(42,10**8)
UNIT=(1,0,F(1513,4),5151,F(5300209,16))
SIGN=(0,F(1,2),42,F(20665,8),137991)
WEIGHTS=tuple((1 if i%4==0 else 2) for i in range(256))
POWER_SUMS=tuple(sum(w**i for w in WEIGHTS) for i in range(5))
M2=POWER_SUMS[2]*UNIT[2]
M3=POWER_SUMS[3]*UNIT[3]
M4=3*M2**2+POWER_SUMS[4]*(UNIT[4]-3*UNIT[2]**2)


def check_spectra():
    for t in range(1,5):
        values=[(F(x*x)-F(43,2))**t for x in range(-8,8)]
        assert sum(values)/16==UNIT[t]
        assert sum((-1)**i*a for i,a in enumerate(values))/16==SIGN[t]
    assert POWER_SUMS==(256,448,832,1600,3136)
    assert (M2,M3,M4)==(314704,8241600,296808632440)
    spectra=[]
    for j in range(2):
        samples=[(z,2*digits(z)[j]**2-43) for z in range(256)]
        assert sum(y for z,y in samples)==0
        spectra.append([transform(samples,k)[0]/2 for k in range(256)])
    assert sum(spectra[0])<LOW and sum(spectra[1])<MIDDLE
    assert sum(spectra[1][k] for k in (1,127,129,255))<27
    print("mass ceilings in millionths",*(ceil(10**6*sum(s)) for s in spectra))
    print("independent low energy moments",M2,M3,M4)


def multiply(a,b):
    out=[0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):
            out[i+j]+=u*v
    return out


@cache
def enumerator(free,pairs,fours):
    counts=[1]
    for n,poly in ((free,[1,1]),(pairs,[1,0,1]),(fours,[1,0,6,0,1])):
        for _ in range(n):
            counts=multiply(counts,poly)
    assert sum(counts)==2**(free+pairs+3*fours)
    return sum(F(counts[2*j]*n,MASKS**2) for j,n in enumerate(masses(128,31)) if 2*j<len(counts))


@cache
def patterns(d):
    return histogram(d)


def ordinary(t,m):
    bounds=[]
    for k in range(1,t+1):
        cells=min(2,1+t-k)+min(2,m)
        s=BLOCKS[cells]
        if k%2:
            assert max(patterns(k))==0
            p=enumerator(0,0,0)
        elif k==2:
            assert max(patterns(k))==64
            p=enumerator(0,64,0)
        else:
            assert k==4 and max(patterns(k))==96
            p=enumerator(0,0,32)
        bounds.append(sqrt_upper(p**s))
    return (LOW*W)**t*(MIDDLE*W)**m*max(bounds)


@cache
def parity_coefficient(t,d):
    total=F(0)
    for powers in product(range(1,t+1),repeat=d):
        left=t-sum(powers)
        if left<0:
            continue
        factor=(1,0,M2,M3)[left]
        choices=F(factorial(t),factorial(left)*prod(factorial(k) for k in powers))
        total+=choices*factor*prod(2**k*SIGN[k] for k in powers)
    return total


def parity_collision(i,j,d):
    if d<=2:
        if min(i,j)==0:
            return enumerator(0,48,0)
        if min(i,j)==64:
            return enumerator(32,16,16)
    return collision(max(rank(i),rank(j)))


def parity(t,m):
    total=F(0)
    for d in range(1,t+1):
        count=0
        weighted=F(0)
        for k in range(d+1):
            s=BLOCKS[1+int(0<k<d)+min(2,m)]
            for i,a in patterns(k).items():
                for j,b in patterns(d-k).items():
                    count+=a*b
                    weighted+=a*b*sqrt_upper(parity_collision(i,j,d)**s)
        assert count==comb(256,d)
        total+=weighted*parity_coefficient(t,d)
    return (MIDDLE*W)**m*total


def report():
    check_spectra()
    loss=RANK_LOSS
    for n in range(1,5):
        bound=F(0)
        for t in range(1,n+1):
            mid=n-t
            base,sign=ordinary(t,mid),parity(t,mid)
            print("low, middle, ordinary and parity norm bounds x10^12",
                  t,mid,ceil(base*10**12),ceil(sign*10**12))
            bound+=comb(n,t)*(base+sign)
        cost=512*DENSITY*(bound/TARGET[n])**2
        loss+=cost
        print("degree, rounded error norm x10^20, threshold, rounded risk x10^15",
              n,ceil(bound*10**20),TARGET[n],ceil(cost*10**15))
    assert TRANSFER*loss<EXCEPTION
    assert TRANSFER*loss>F(40,10**8)
    print("joint exception including rank and first success x10^15",ceil(TRANSFER*loss*10**15))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    report()
