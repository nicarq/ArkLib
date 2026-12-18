"""Matched one-column distributions with a different joint law of the response excesses."""
from fractions import Fraction as F
from functools import cache
from math import ceil
from exterior import K, MU, c, price, shape, verify


@cache
def reference(u,t,d,h,g):
    n = t-d
    table = [max(price(m,u+n*max(0,x-MU)+g) for m in range(d,h+1)) for x in range(14337)]
    first = F(sum(y*p for y,p in zip(table,c.grid_counts(),strict=True)),2**512)
    second = F(sum(y*y*p for y,p in zip(table,c.grid_counts(),strict=True)),2**512)
    assert n>0 and second>=first**2
    return first,(second-first**2)/n


def columns(g):
    for j in range(512):
        u,t,d,h = shape(j,True)
        yield reference(u-9520*(96<=j<120),t,d,h,g)


def spread(g,a,b):
    loads = [0]*b
    for j in range(512):
        tape = [t for t in range(b) if (t+a*j)%b<a]
        assert len(tape)==a
        for t in tape:
            loads[t] += 1
    assert sum(loads)==512*a and max(loads)==3
    ordinary = list(columns(0))
    raised = list(columns(g))
    mean = 512+sum(x for x,v in ordinary)+3*max(x for x,v in raised)
    var = sum(v for x,v in ordinary)+3*max(v for x,v in raised)
    assert mean*10**6<=325840*K and var*10**9<=14356*K**2
    density = 1/(1-F(300*128*99,2**32))
    bound = density*var/(K-mean)**2
    print("excess and marginal, max simultaneously raised",g,F(a,b),max(loads))
    print("mean ppm, variance ppb and joint failure ppm ceilings",
          ceil(10**6*mean/K),ceil(10**9*var/K**2),ceil(10**6*bound))
    assert bound<F(32,10**6)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    verify()
    spread(6100,11,2500)
    spread(6800,1,200)
