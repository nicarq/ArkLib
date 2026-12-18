from fractions import Fraction as F
from functools import cache
from math import ceil, isqrt
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"score"))
import tariff as t
from paths import PAIRS, Q

BASE = 464738597680
UNIT = t.UNIT
RHO = F(Q,Q-99*1280)
START = F(251,250)
TAIL = F(199,200)**4096


def parts(plan):
    for b in t.sets(min(plan,296)):
        yield t.options(min(plan,296),b)
    if plan==300:
        for pair in PAIRS:
            yield [tuple(t.position(80*29+8*a) for a in pair)]


@cache
def aggregate(plan):
    groups = list(parts(plan))
    assert sum(len(choices[0]) for choices in groups)==plan
    for choices in groups:
        assert len({len(g) for g in choices})==1
    def component(choices,k):
        return max(t.block(g)[k] for g in choices)
    data = [(component(row,1), component(row,2), component(row,6)) for row in groups]
    sizes = [isqrt(b)+1 for _,b,_ in data]
    weights = [F(x,sum(sizes)) for x in sizes]
    assert sum(weights)==1 and min(weights)>0
    return tuple(sum(row[j]/w**(k-1) for w,row in zip(weights,data,strict=True))
                 for j,k in enumerate((1,2,6)))


def price(plan,m=BASE,extra=0,share=F(0),fallback=False):
    p,c,h = t.parameters(m)
    first,second,sixth = aggregate(plan)
    assert 0<=share<1 and extra>=0 and (share or not extra)
    moments = (first,second/(1-share),sixth/(1-share)**5)
    if share:
        moments = tuple(x+F(extra**k,share**(k-1)) for x,k in zip(moments,(1,2,6),strict=True))
    assert c<=F(7,500) and p>=c/5
    linear,square = c,5*c/4
    if fallback:
        floor = F(9,1000)
        assert p<floor
        linear,square,p = 0,5*c/4+c*c/(4*(floor-p)),floor
    cutoff = 8*plan*F(t.MASS-t.square_cdf(1)[t.CAP],t.MASS)
    a,b,d = moments
    return START*RHO*(p+linear*h*a+square*h*h*b+F(5,4)*h**6*d+cutoff)+F(1,2**77)+TAIL


def threshold(plan,fallback,retained):
    bound = F(1,100)-retained
    def best(x):
        return min((price(plan,extra=x,share=F(i,100),fallback=fallback),i)
                   for i in range(1,80))
    lo,hi = 0,600
    assert best(0)[0]<bound<=best(hi*10**8)[0]
    while lo+1<hi:
        mid = (lo+hi)//2
        if best(mid*10**8)[0]<bound:
            lo=mid
        else:
            hi=mid
    cost,w = best(lo*10**8)
    print("plan, fallback, sixth norm, share percent, total ppm",plan,int(fallback),
          lo*10**8,w,ceil(10**6*(cost+retained)))
    assert cost+retained<F(1,100)


def compare():
    assert sum(t.moments(t.position(i))[0] for i in range(2400))==BASE
    assert F(2**32,Q)**1280<RHO
    for n in (126,296,300):
        assert aggregate(n)[0]==8*n
        for m in (470,480,490,500,505):
            ppm = ceil(price(n,m*UNIT)*10**6)
            print("plan, budget, extra room, ppm",n,m*UNIT,m*UNIT-BASE,ppm)
        for flag in (False,True):
            threshold(n,flag,F(0) if n==300 else F(1,10**4))
    for n,m in ((126,490),(296,480),(300,480)):
        print("plan, fallback budget, ppm",n,m*UNIT,ceil(10**6*price(n,m*UNIT,fallback=True)))
    for n,x,w in ((126,27,70),(296,19,48),(300,20,47)):
        charge = F(0) if n==300 else F(1,10000)
        total = price(n,extra=x*UNIT,share=F(w,100),fallback=True)+charge
        print("plan, simpler fallback norm, weight, ppm",n,x*UNIT,w,ceil(total*10**6))
        assert total<F(1,100)
    for line in (ROOT/"score/flexible.log").read_text().splitlines():
        if "missed," in line:
            name,extra = line.split()[0],int(line.split()[-5])
            assert BASE+extra<=467*UNIT
            print(name,"without image data",BASE+extra)
    for name in ("two","repeat"):
        rows = [r.split() for r in (ROOT/"score/examples.log").read_text().splitlines()
                if r.startswith(name+" band,")]
        assert len(rows)==4
        for i,row in enumerate(rows):
            target,scale,_,_ = t.BANDS[i]
            typ,_,u,v,w = map(int,row[-5:])
            assert i==typ and u<=target and v<=t.V and w<=scale
        print(name,"without image data",BASE)
    assert 0<price(300,467*UNIT)<F(1,100)
    print("plan 300 at 467 billion, ppm",ceil(10**6*price(300,467*UNIT)))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    compare()
