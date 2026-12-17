import packed as pk
import tails as t
from fractions import Fraction as F
from math import comb,factorial,log2
from functools import lru_cache
from pathlib import Path
import sys
P=1/112
A=256/341

@lru_cache(None)
def err(b,n,e,pure,dosign=True):
    q={m:pk.estimate(m,n,e,b,dosign) for m,x in pk.E.items() if any(x.get(h) for h in range(1,5))}
    one=min(q[0],.638**(31*pure+n-e-pure))
    two=sum(q[m]*2*x.get(2,0)*P**2 for m,x in pk.E.items() if m in q)
    four=sum(q[m]*24*x.get(4,0)*P**4 for m,x in pk.E.items() if m in q)
    odds=[0,one,two,q[0],four+6*P*two]
    return [t.tail.up(g+F(sum(comb(k,j)*A**j*(1-A)**(k-j)*odds[j] for j in range(1,k+1))))
          for k,g in enumerate(t.even_bounds(),1)]

def test(n,e,pure,lim=22200000,colors=2,sg=True,s=4):
    best=(5000,0)
    total=0.
    for b in range(s,233,s):
        er=tuple(map(max,zip(*(err(b+2,n,y,pure,sg) for y in range(e+1)))))
        u,x=t.fixed(er,lim,lim>15000000,colors)
        best=min(best,(x+b-s,b,x,[round(float(v),7) for v in er]))
        total+=2.**(-(x+b-s))
    return round(-log2((total+2**-232)*26.3),2),best

if __name__=='__main__':
    for n,e,p in [(2,0,2),(2,0,0),(2,1,1),(2,1,0),(1,0,1),(1,0,0)]:
        for lim in [11000000,22200000]:
            print(n,e,p,lim,test(n,e,p,lim,2),flush=True)
