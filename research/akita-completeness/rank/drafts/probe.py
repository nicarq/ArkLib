from repeated import *
import strata as s
from itertools import product
from collections import Counter
from math import factorial
import tails as t

@lru_cache(None)
def parity(n):
    return F(sum(comb(128,r)*abs(sum((-1)**i*comb(r,i)*comb(128-r,31-i) for i in range(32)))**n for r in range(129)),2**(128+98*n))

@lru_cache(None)
def broad(m,odd):
    a=Counter(pk.pack[m]) if odd else Counter({0:1})
    if not odd:
        for v in range(m+1,128):a.update(pk.pack[v])
    return a

@lru_cache(None)
def upper(m,v,b,n,odd):
    M=2**b
    p=t.tail.up(peak(n)*2**256)/2**256
    if v==4:
        if m==0 and odd:return F()
        return min(F(1),parity(n)*2**(48+m+b))
    if v==3:return F() if odd else min(F(1),p*2**(48+m+b),parity(n)*M*2**m)
    if v:
        if odd:return F()
        return min(F(1),M*(p if v==1 or m==0 else min(parity(n),p*2**m)))
    l=F(1)
    z=0
    for w,d in sorted(broad(m,odd).items()):
        x=min(l,p*M*d*(2**(w+m) if w else 1))
        z+=x*t.R**w
        l-=x
        if l==0:break
    return t.tail.up(z)

@lru_cache(None)
def part(d,v,b,n,odd):
    if d%2:return upper(0,v,b,n,odd)
    return min(F(1),sum(upper(m,v,b,n,odd)*row[d]*factorial(d)*t.P**d for m,row in pk.E.items() if d in row))

@lru_cache(None)
def err(b,n,odd):
    return tuple(t.tail.up(sum(x*part(d,v,b,n,odd) for (v,d),x in s.weights(k).items())) for k in range(1,5))

def test(n,lim=22200000,c=2,step=4,stop=232,detail=False,odd=None):
    best=(5000,0)
    total=F()
    for b in range(step,stop+1,step):
        er=err(b+2,n,odd) if odd!=None else tuple(map(max,zip(err(b+2,n,False),err(b+2,n,True))))
        u,x=t.fixed(er,lim,lim>15000000,c)
        best=min(best,(x+b-step,b,x,[round(float(v),7) for v in er]))
        if detail and b%12==0: print(b,x,[round(float(v),7) for v in er])
        total+=F(1,2**(x+b-step))
    v=t.bits((total+F(1,2**stop))*26*F(1009,1000))
    return v,best

if __name__=='__main__':
    for n in range(4,13):
        print(n,-log2(peak(n)),test(n),test(n,odd=n%2),flush=True)
