from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import comb, isqrt
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"exterior"))
from cost import Q, SCALE, STAIRS, bits, kind

LANES = 8
WIDTH = 224
MEAN = 22 * WIDTH
RADIUS = 42 * WIDTH
CAP = 9200
PRICE = ((105000,60),(242000,130))
BUDGET = F(67,100)
EXCESS = F(315,1000)
DENSITY = F(10001,10000)
EPSILON = DENSITY / 2**91
COVER = F(16,2**128)

def segments():
    parts = []
    for label in range(8):
        start = (15808+128*label)%1024
        end = start+128
        parts.append((label,tuple(range(start,min(end,1024)))))
        if end>1024:
            parts.append((label,tuple(range(end-1024))))
    assert sorted(i for _,part in parts for i in part)==list(range(1024))
    return parts

def compose(a,b):
    assert len(a)==len(b) and a[0]==b[0]==1
    return tuple(sum(comb(k,j)*a[j]*b[k-j] for j in range(k+1)) for k in range(len(a)))

@lru_cache(None)
def repeat(v,n):
    if n==0:
        return (1,)+(0,)*(len(v)-1)
    if n==1:
        return v
    t = repeat(v,n//2)
    both = compose(t,t)
    return compose(v,both) if n%2 else both

def scaled(v,m):
    return tuple(x*m**i for i,x in enumerate(v))

def weight(v,n):
    return compose(repeat(v,n//4),repeat(scaled(v,2),3*n//4))

def ceil_sqrt(x):
    return isqrt(x-1)+1 if x else 0

@lru_cache(None)
def cell(degree):
    assert degree%2==0
    laws = []
    for r in range(4):
        squares = [v*v for v in range(-8,8) if v%4==r]
        mu = sum(squares)//4
        assert mu==(24,21,20,21)[r]
        law = []
        for i in range(degree+1):
            v,rem = divmod(sum((s-mu)**i for s in squares),4)
            assert rem==0
            law.append(v)
        laws.append(tuple(law))
    assert all(abs(x)<=m for v in laws for x,m in zip(v,laws[0]))
    lifted = weight(laws[0],128)
    step = 2*128//LANES
    lane = weight(tuple(step**i if i%2==0 else 0 for i in range(degree+1)),LANES)
    absolute = tuple(m if i%2==0 else ceil_sqrt(lane[i-1]*lane[i+1]) for i,m in enumerate(lane))
    total = list(compose(absolute,lifted))
    total[1] = 0
    assert total[2]==(32+4*96)*576+(2+4*6)*32**2
    return tuple(total)

def polynomial(a,b,k):
    moments = cell(2*k)
    law = tuple(sum(comb(i,j)*a**(i-j)*b**j*moments[i+j] for j in range(i+1))
                for i in range(k+1))
    return law,a*RADIUS+b*RADIUS**2

def root_up(x,k):
    assert x>=0 and k>0
    lo,hi = -1,1
    while hi**k<x:
        hi *= 2
    while hi-lo>1:
        mid = (hi+lo)//2
        if mid**k>=x:
            hi = mid
        else:
            lo = mid
    assert (hi==0 or (hi-1)**k<x) and x<=hi**k
    return hi

def group_bound(n,w,k,prices):
    assert k>0 and k%2==0 and 0<=w<=n
    x,l = polynomial(*prices[0],k)
    y,h = polynomial(*prices[1],k)
    ideal = compose(repeat(x,n-w),repeat(y,w))[k]
    return ideal+EPSILON*((n-w)*l+w*h)**k

def total_norm(k,prices):
    groups = Counter((len(p),sum(kind(3*j%512) for j in p)) for _,p in segments())
    return sum(m*root_up(group_bound(n,w,k,prices),k) for (n,w),m in groups.items())

def ideal_bits(uniform,retry=F(0)):
    tenth = F(1009,1000)**10*64*uniform**9
    e = bits(tenth)//10
    while F(1,2**e)<=retry or (F(1,2**e)-retry)**10<=tenth:
        e -= 1
        assert e>=0
    return e

def energy():
    print("mean_limit\torder\tuniform_bits\tideal_bits")
    norms = {k:total_norm(k,((1,0),(1,0))) for k in range(2,26,2)}
    for limit in (25,26,27,28,30,32,35,38,40):
        cutoff = (limit-22)*WIDTH*1024
        u,k = min((F(v,cutoff)**k+COVER,k) for k,v in norms.items())
        print(limit,k,bits(u),ideal_bits(u),sep="\t")

def risk():
    assert F(2**32,Q)**2048<=DENSITY
    k = 10
    bound = total_norm(k,PRICE)
    atom = min((cell(i)[i]+EPSILON*RADIUS**i)/(CAP-MEAN)**i for i in range(2,66,2))
    charge = (F(bound,SCALE)/EXCESS)**k
    u = COVER+1024*atom+charge
    retry = (BUDGET+EXCESS)**4096
    print("order\tnorm_upper\tcell_bits\tpenalty_bits\tuniform_bits\tideal_bits\tretry_bits\tcombined_bits")
    print(k,bound,bits(atom),bits(charge),bits(u),ideal_bits(u),bits(retry),
          ideal_bits(u,retry),sep="\t")

def envelope(c,t,n):
    assert n in (0,1,2)
    a,b = PRICE[t]
    best = 0
    for lower,price in STAIRS:
        if lower>c+n*CAP:
            break
        if n==0:
            best = price
            continue
        s = max(0,lower-c)-n*MEAN
        correction = max(0,n*a+2*b*s)**2-(n*a)**2
        best = max(best,price-correction//(4*n*b))
    return best

if __name__=="__main__":
    energy()
    risk()
