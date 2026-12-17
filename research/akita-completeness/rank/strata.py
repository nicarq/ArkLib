"""Fourier weights and bounds for one or two independent signed masks per position."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import factorial
from itertools import product
import packed as pk
import tails as t

def partitions(k):
    if not k:
        yield ()
        return
    for shape in partitions(k-1):
        yield shape+(1,)
        for i in range(len(shape)):
            yield shape[:i]+(shape[i]+1,)+shape[i+1:]

@lru_cache(None)
def frequencies(r):
    def div(v):
        n=2**v
        return sum(F(2*(16-min(j,32-j))**2-171,341)**r for j in range(0,32,32//n))/n
    return tuple(div(v)-div(v+1) for v in range(5))+(div(5),)

@lru_cache(None)
def weights(k):
    out=Counter()
    for shape in partitions(k):
        for powers in product(range(6),repeat=len(shape)):
            s=min(powers)
            if s==5:continue
            d=powers.count(s)
            mass=t.P**(k-len(shape))
            for size,v in zip(shape,powers):mass*=frequencies(size)[v]
            out[s,d]+=mass
    return out

def mult(m):
    return min(2**m,pk.pair*2**max(m-64,0))

@lru_cache(None)
def top(m,s,b,n,e,pure,sg=True):
    if s:
        if n>e:
            if s<4:return F(0)
            if m==0:return F(0)
        if s==3 and m==0:
            return min(F(1),F(2**b,2**(114*n)))
        if s<=2:
            return min(F(1),F(2**b,2**(n*(129 if s==1 or m==0 else 98))))
        cap=mult(m)
        if s==4:
            cap=min(2**98,cap*2**48)
        return min(F(1),F(cap**n*2**b,2**(98*n)))
    left=2**(129*n)
    value=F()
    for w,num in sorted(pk.hist(m,n,e,sg).items()):
        if w==0:num=min(num,1)
        x=min(left,num*2**b)
        value+=x*t.R**w
        left-=x
        if not left: break
    return t.tail.up((value+left*t.R**65)/2**(129*n))

@lru_cache(None)
def aggregate(d,s,b,n,e,pure,sg):
    if d%2:
        if d==3 and s==3 and n==e:return min(F(1),F(2**b,2**(98*n)))
        z=top(0,s,b,n,e,pure,sg)
        if s==0 and d==1:z=min(z,t.R**(31*pure+n-e-pure))
        return z
    out=F()
    for m,row in pk.E.items():
        if d not in row:continue
        out+=top(m,s,b,n,e,pure,sg)*row[d]*factorial(d)*t.P**d
    return min(F(1),out)

@lru_cache(None)
def err(b,n,e,pure,sg=True):
    return tuple(t.tail.up(sum(mass*aggregate(d,s,b,n,e,pure,sg)
        for (s,d),mass in weights(k).items())) for k in range(1,5))

