from fractions import Fraction as F
from functools import lru_cache
from math import ceil
from pathlib import Path

D=10**18
rates=dict((int(a),F(int(b),10**9)) for a,b in (s.split() for s in (Path(__file__).resolve().parents[1]/'law'/'rejection.txt').read_text().splitlines()))

@lru_cache(None)
def series(x,upper=False):
    assert 0<=x<=24
    a=F(1)
    total=a
    for i in range(1,100):
        a=a*x/i
        total+=a
    if upper:total+=a
    return total

def up(x):
    return F(ceil(D*x),D)

@lru_cache(None)
def cost(cap):
    return up(series(4*rates[cap],True))

@lru_cache(None)
def price(tenths):
    assert 0<=tenths<200
    return up(1/series(F(tenths,10)))

def envelope(cols):
    used=0
    worst=0
    product=1
    for j,row in enumerate(cols):
        n=sum(r[0] for r in row)
        mu=F(sum(sum(r[1:]) for r in row),4)+n*224*F(85,4)+224*(80<=j<144 or 208<=j<240)
        variance=416*n*F(1513,4)
        e=max(26000,500*ceil(mu/500))
        v=cost(e)
        if n:
            used+=1
            while True:
                a=e-mu
                exponent=a**2/(2*(variance+85*a/3))
                if exponent>=20:break
                assert cost(e+500)>=cost(e)
                v+=price(int(10*exponent))*(cost(e+500)-cost(e))
                e+=500
        worst=max(e,worst)
        product*=ceil(D*v)
    reject=F(280,1000)
    assert product<=D**512*series((4*512*reject-36)/64)**64
    return reject,up(used/series(20)+1/series(18)),used,worst
