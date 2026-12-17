from pathlib import Path
import sys
from math import exp,log,log2
from functools import lru_cache
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'single'))
import proof as p
from fractions import Fraction as F
@lru_cache(None)
def factor(t):
    def B(w):
        return log(sum(exp(t*w*i*i) for i in range(-16,16))/32)
    return 6*B(1)+18*B(2)+4*log(2**32/p.Q)

@lru_cache(None)
def early(b):
    return [float(x/p.M**j) for j,x in enumerate(p.t.tail.moments(p.envelope(b,1)))]
@lru_cache(None)
def mgf(b,i):
    x=p.M*i/10**6
    if b<0:
        v=float(p.second(-b))
        h=.48
        return log(1+x*.638**31+v*(exp(h*x)-1-h*x)/h**2+.375*x/(100-x)*exp(x*h)*float(p.mod16()))
    m=early(b)
    return log(1+x*m[1]+x*x/2*m[2]+x**3/6*m[3]+(exp(x)-1-x-x*x/2-x**3/6)*m[4])
grid=[16,32,40,44,46,48,49,50,51,52]+list(range(-1,-10,-1))
def mass(b):
    if b>0:
        i=grid.index(b)
        return 0 if not i else grid[i-1]
    return max(52,-log2(float(12*p.challenge_mass(-b))))
def point(b,c,u,n=12):
    best=(-1000,None,None)
    for r in [4,5,6,7,8,9,10,12,16,20,24]:
        a=(r-1)/r
        for i in range(60,280,3):
            t=a*i/10**6
            score=t*(u-9805824-86016-896*n)
            score-=a*512*mgf(b,i)+3072/c*factor(c*t)+32*n/r*factor(t*r)
            best=max(best,(score/log(2),r,i))
    return best
if __name__=='__main__':
 for c in (1,2,3):
    for u in [23500000,23600000,23700000,23800000]:
        vals=[(round(.9*s+mass(b)-13,2),b,r,i) for b in grid for s,r,i in [point(b,c,u)]]
        print(c,u,sorted(vals)[:3])
