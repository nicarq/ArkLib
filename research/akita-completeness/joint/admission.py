"""L3 encoding using a cubic hinge and a mixture of exact binomial tails."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import comb,ceil
import json
import sys
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'selection'))
from law import cylinders

N=372
GRID=4096
CUT=2100
DYAD=2**100

def up(x):
    return F(ceil(x*DYAD),DYAD)

@lru_cache(None)
def mixture():
    row=Counter()
    for n,k,forced in cylinders(128,31,2**98):
        row[95*(31-k)+max(0,126*k-31*n)]+=comb(n,k)
        assert len(forced)==31-k
    assert sum(row.values())==2**98
    dist={0:1}
    for _ in range(12):
        new=Counter()
        for a,x in dist.items():
            for b,y in row.items():
                if a+b<=CUT:
                    new[a+b]+=x*y
        dist=new
    return dist

@lru_cache(None)
def hinge(t,h):
    assert t>h>=0
    return tuple(sum(comb(m,k)*max(0,16*(2*k-m)-h)**3 for k in range(m+1))
                 for m in range(N+1))

@lru_cache(None)
def tail_mass(grid,t,h):
    table=hinge(t,h)
    num=0
    assert 0<=grid<=GRID
    for m in range(N+1):
        num+=comb(N,m)*grid**m*(2*(GRID-grid))**(N-m)*table[m]
    return min(F(1),up(F(num,(2*GRID)**N*(t-h)**3)))

def raw(E,h=430,j=466):
    grouped=Counter()
    for extra,count in mixture().items():
        g=min(GRID,ceil(F((31*E+extra*256)*GRID,256*126*N)))
        grouped[g]+=count
    total=2**(98*12)
    error=F(total-sum(grouped.values()),total)
    for g,c in grouped.items():
        error+=F(c,total)*(tail_mass(g,496,h)+tail_mass(g,529,j))
    return up(error*65536)

def overflow(E):
    return min(F(1),raw(E))

def mixed(histogram):
    assert sum(histogram.values())==512
    assert all(e>=0 and n>=0 for e,n in histogram.items())
    return min(F(1),sum(n*raw(e) for e,n in histogram.items())/512)

def report():
    tab=[]
    for e in (38400,40800,43008,45000,46000,46500,47000,48000):
        u=overflow(e)
        ppm=ceil(10**6*u)
        power=F(ppm,10**6)**4096
        b=power.denominator.bit_length()-power.numerator.bit_length()
        b=max(0,b-int(2**b*power>=1))
        tab.append(dict(energy=e,overflow_ppm=ppm,bits_4096=b))
    assert tab[4]['overflow_ppm']<=960637
    assert F(960637,10**6)**4096<F(1,2**237)
    assert F(10**6,10**6-960637)<26
    examples=[]
    for hist in ({43008:384,50000:128},{43008:432,52000:80},{38400:480,56000:32}):
        ppm=ceil(10**6*mixed(hist))
        assert ppm<=960637
        examples.append(dict(histogram=hist,overflow_ppm=ppm))
    return dict(uniform=tab,mixed=examples)

if __name__=='__main__':
    print(json.dumps(report(),indent=2))
