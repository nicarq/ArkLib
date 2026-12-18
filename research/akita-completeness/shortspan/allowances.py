from math import ceil, isqrt
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from collections import Counter
from hashlib import sha256
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parents[1]
sys.path[:0]=[str(ROOT/"characters"),str(ROOT/"slices")]
from prefix_cost import width, harmonic, RATE, EXCEPTION
import prices_full as grid
from rates import PAIRS
from tariff import UNIT, CAP, MASS, sets, square_cdf, parameters

TRACE=8*((64*126976)**2//9)
OPENING=F(1,10**9)
TAIL_MODES=F(1,10**6)
BANDS=((25200,1287,5,15),(25400,1287,4,15),(20600,1183,5,20),
       (20350,1183,5,20),(34900,1183,4,20))


def band(j):
    return 4 if 96<=j<120 else grid.t.band(j)


def capacity(i):
    _,w,_,k=BANDS[i]
    return ceil((33500*UNIT+k*w**4)/RATE)


def columns(b,a):
    return tuple((3312+80*b+8*a+d)%512 for d in range(8))


def types(b):
    for a in range(10):
        i,={band(j) for j in columns(b,a)}
        yield i


def bands():
    assert not grid.tariff.cache_info().currsize
    grid.TYPES=BANDS
    grid.capacity=capacity
    energy=isqrt(TRACE//208)
    center=ceil(F(186*energy+37531648,126976))
    assert center==1074
    a,b=harmonic((0,64*UNIT,64*UNIT,0))
    print("trace limit, combined input energy, high center",TRACE,energy,center)
    print("harmonic second and fourth bounds",a,b)
    counts=Counter(j for i in range(30) for k in range(10) for j in columns(i,k))
    for j in range(512):
        i=band(j)
        u,w,m,k=BANDS[i]
        assert counts[j]==m
        c,n=(4816,157353) if i<2 else (14336 if i==4 else 0,0)
        assert u-50<19264+center+224*(80<=j<272)+c<=u
        assert width(a,b,64,128,n)==w
        assert capacity(i)*RATE>=33500*UNIT+k*w**4
    assert list(columns(29,0))==list(range(8)) and columns(29,3)[-1]==31
    print("capacities",*(capacity(i) for i in range(5)))


def parts(n):
    for b,size in sets(min(n,296)).items():
        kinds=tuple(types(b))
        if n==126:
            yield sorted(set(tuple(sorted(p)) for p in combinations(kinds,size)))
        else:
            yield [kinds[-size:]]
    if n==300:
        for pair in PAIRS:
            yield [tuple(tuple(types(29))[i] for i in pair)]


@cache
def aggregate(n):
    choices=list(parts(n))
    assert sum(len(part[0]) for part in choices)==n
    data=[tuple(max(grid.block(p)[k] for p in part) for k in (1,2,6)) for part in choices]
    sizes=[1+isqrt(m[1]) for m in data]
    weights=[F(s,sum(sizes)) for s in sizes]
    assert min(weights)>0 and sum(weights)==1
    return tuple(sum(m[j]/w**(k-1) for m,w in zip(data,weights,strict=True))
                 for j,k in enumerate((1,2,6)))


def baseline():
    return sum(BANDS[band(j)][2]*grid.moments(band(j))[0] for j in range(512))


def risk(n,m):
    a,b,d=aggregate(n)
    p,c,h=parameters(m)
    c*=RATE
    p*=RATE
    assert 0<c<=F(7,500) and p>=c/5
    charge=p+c*h*a+F(5,4)*(c*h*h*b+h**6*d)
    cutoff=8*n*F(MASS-square_cdf(1)[CAP],MASS)
    return grid.START*grid.RHO*(charge+cutoff)+F(1,2**77)+grid.TAIL+EXCEPTION+OPENING+TAIL_MODES


def outputs():
    table=sha256(Path("levels.txt").read_bytes()).hexdigest()
    assert table==(ROOT/"slices/hits.log").read_text().splitlines()[-1].split()[-1]
    print("price checks",sum(grid.verify(i) for i in range(5)))
    base=baseline()
    print("baseline",base)
    for n in (300,296,126):
        for m in ([base] if n==300 else [base,500*UNIT,510*UNIT,514*UNIT]):
            bound=risk(n,m)
            print("images, budget, excess, risk per trillion, ppm",n,m,m-base,ceil(10**12*bound),ceil(10**6*bound))
            assert bound<F(1,100)
    print("negative control, 296 images at 515 billion, ppm",ceil(10**6*risk(296,515*UNIT)))
    assert risk(296,515*UNIT)>F(1,100)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    bands()
    outputs()
