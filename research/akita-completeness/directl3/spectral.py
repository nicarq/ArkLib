from fractions import Fraction as F
from itertools import product
from math import isqrt
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"residue"))
from verify import cos_bound, digits, GRID, transform


def parity_grid(p):
    grid=[(z,2*digits(z)[1]**2-43) for z in range(p,256,2)]
    assert sum(v for _,v in grid)==0
    c=transform(grid,2)[0]
    assert 4*c*c <= F(444,10)
    assert 896*c <= 2985
    scale=128*GRID
    squares=[]
    for z,y in grid:
        terms=[sorted(v*endpoint for endpoint in cos_bound(2*h*(z-w)))
               for w,v in grid for h in (1,2)]
        below,above=map(sum,zip(*terms))
        lo,hi=y*scale//2-above,y*scale//2-below
        assert 100*max(abs(lo),abs(hi))<=1051*scale
        squares.append((z,0 if lo<=0<=hi else min(lo**2,hi**2),max(lo**2,hi**2)))
    denominator=128*scale**2*GRID
    amplitudes=[]
    for k in range(128):
        norm=0
        for phase in (0,-128):
            intervals=[sorted(x*c for x,c in product((l,h),cos_bound(2*k*z+phase)))
                       for z,l,h in squares]
            lo=sum(t[0] for t in intervals)
            hi=sum(t[-1] for t in intervals)
            if k==1 and phase==0:
                assert hi<=0
            norm+=max(abs(lo),abs(hi))**2
        amplitudes.append(F(isqrt(norm)+1,denominator))
    assert amplitudes[0]<=F(1528,100)
    assert 2*amplitudes[2]<=23 and sum(amplitudes[3:-2])<=466
    print("parity",p,"constant at most 15.28, residual amplitude at most 10.51")


def bounds():
    for p in range(2):
        parity_grid(p)
    for t in range(-64,65):
        upper=max(map(abs,cos_bound(4*t)))
        assert 10**9*(GRID-upper)>=GRID*(400000*t*t-125*t**4)
    assert 448*1051<=4710*100
    assert F(1051,100)**2<=282-F(2272,100)
    assert 31617-F(2272,100)*832<=12714
    assert F(444,10)**2*(3*416**2+3*832*F(1,1000)+16**2)<180**4
    assert 129793<19**4
    print("129 cosine comparisons, fourth roots 180 and 19, second moment ceiling 12714")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    bounds()
