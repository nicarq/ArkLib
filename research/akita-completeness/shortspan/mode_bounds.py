from collections import Counter
from itertools import product
from math import ceil, factorial
from pathlib import Path
from fractions import Fraction as F
import sys

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"characters"))
from digit_law import digits, transform, DENSITY, TRANSFER, RANK_LOSS
from verify import GRID, cos_bound

SCALE=10**12
DIGITS=range(-8,8)
COST=F(83,10)
SQUARE=832
PAIRS=448**2-SQUARE
FEES=tuple(map(int,(ROOT/"powers/fees.txt").read_text().splitlines()[0].split()))


def loss(k):
    a=k%128
    return F(FEES[min(a,128-a)],100000)


def match(x,y):
    return F(301000*(x*x+y*y+6*x*y)-120*(x+y)**4,10**9)


def decay(x):
    assert 0<=x<40
    d=1<<18
    a=ceil(SCALE*d/(d+x))
    for _ in range(18):
        a=(a*a+SCALE-1)//SCALE
    return F(a,SCALE)


def low_modes():
    assert len(FEES)==65
    for d,f in enumerate(FEES):
        assert 0<=f<=100000 and (100000-f)*GRID>=100000*cos_bound(2*d)[1]
    pairs=((1,1,F(2,3),F(99,100)),(2,2,F(67,100),F(39,10)),
           (2,3,F(7,10),F(24,10)),(3,3,F(67,100),F(128,100)))
    diagonal=(F(49,100),F(112,100))
    for x in range(-16,17):
        for k,a in enumerate(diagonal,2):
            assert loss(k*x)>=a*match(x,x)
        for y in range(-16,17):
            for k,l,p,a in pairs:
                assert loss(k*x+l*y)>=a*(p*match(x,y)+(1-p)*match(x,-y))
    linear=PAIRS*decay(COST*pairs[0][3])+SQUARE//2*decay(COST*diagonal[0])
    matching=(PAIRS+SQUARE//2)*decay(COST)
    small=SQUARE*(38+23*decay(COST*diagonal[0])+466*decay(COST*diagonal[1]))
    small+=PAIRS*sum(m*decay(COST*p[-1]) for m,p in zip((45,42,10),pairs[1:],strict=True))
    print("rounded linear, matching and low remainder",ceil(linear),ceil(matching),ceil(small))
    assert max(linear,matching)<=64 and small<=32100


def upper_root(value,n):
    assert 0<=value<=1 and n>0
    numer=value.numerator*SCALE**n
    lo,hi=-1,SCALE
    while hi-lo>1:
        mid=(lo+hi)//2
        if mid**n*value.denominator>=numer:
            hi=mid
        else:
            lo=mid
    return F(hi,SCALE)


def spectrum():
    mass=[0]*65
    for p in (0,1):
        v=[(z,2*digits(z)[1]**2-43) for z in range(p,256,2)]
        for k in range(2,65):
            a=transform(v,k)[0]
            b=transform(v,128-k)[0] if k!=64 else 0
            mass[k]=max(mass[k],F(ceil((a+b)*10**6),10**6))
    assert sum(mass)<=37
    assert mass[2]**2<=45 and mass[2]*mass[3]<=21 and mass[3]**2<=10
    print("envelope mass in millionths",ceil(sum(mass)*10**6))
    return mass


def forms(k):
    grid=list(product(DIGITS,repeat=2))
    return [Counter((k*f(x,y))%128 for x,y in grid) for f in
            (lambda x,y:x,lambda x,y:x+y,lambda x,y:y-x)]


def exponential(read):
    return [int(SCALE*decay(F(245,1000)*4*read*loss(j))) for j in range(128)]


def contraction(a,b,table):
    return max(sum(u*v*table[(s+sign*t)%128] for s,u in a.items() for t,v in b.items())
               for sign in (-1,1))


def paired(k,l,table):
    return max(sum(table[(i*(x+y)+sign*j*(y-x))%128] for x,y in product(DIGITS,repeat=2))
               for i,j in ((k,l),(l,k)) for sign in (-1,1))


def high_modes():
    mass=spectrum()
    laws={k:forms(k) for k in range(2,65)}
    tables={r:exponential(r) for r in (2,4)}
    single=F(0)
    different=F(0)
    same=F(0)
    for k in range(4,65):
        a=laws[k]
        vals=[sum(u*tables[2][s] for s,u in law.items()) for law in a]
        first,last=F(max(vals),256*SCALE),F(max(vals[1:]),256*SCALE)
        single=max(single,upper_root(first**32*last**89,2))
        if mass[k]==0:
            continue
        for l in range(2,k+1):
            if mass[l]==0:
                continue
            weight=mass[k]*mass[l]*(1 if k==l else 2)
            for read,table in tables.items():
                vals=[max(contraction(law,b,table) for b in laws[l]) for law in a]
                den=256**2*SCALE
                first,last=F(max(vals),den),F(max(vals[1:]),den)
                if read==2:
                    different+=weight*upper_root((first**32*last**89)**3,8)
                else:
                    overlap=F(paired(k,l,table),256*SCALE)
                    same+=weight*upper_root(first**32*last**57*max(last,overlap)**32,4)
    bounds=[SQUARE*466*single,2*224**2*different,(PAIRS-2*224**2)*same]
    total=sum(bounds)
    print("fourth norms, diagonal, distinct cells and same cell in millionths",
          *(ceil(x*10**6) for x in bounds))
    print("total fourth norm in millionths",ceil(total*10**6))
    risk=TRANSFER*(RANK_LOSS+512*DENSITY*(total/1400)**4)
    print("high remainder risk per trillion",ceil(10**12*risk))
    assert total<=8 and risk<=F(1,10**6)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    low_modes()
    high_modes()
