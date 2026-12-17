from fractions import Fraction as F
from functools import lru_cache

Q = 2**32-99
LIMIT = 1200
BINS = 4096
SCALE = 2**56

def up(x):
    return -(-x.numerator//x.denominator)

@lru_cache(None)
def sin_lower(x):
    assert 0<x<=F(1,2)
    return max(2*x,3*x-(3*x)**3/6)

def batches(p):
    k = 1
    while k<p//2:
        step = max(1,min(p//BINS//16*16,k//512*16))
        end = min(k+step,p//2)
        for first in range(k,min(k+16,end)):
            count = (end-first+15)//16
            yield first,count
        k = end

@lru_cache(None)
def spectrum(d):
    assert d in range(8)
    h = 16**d
    p = h*16
    total = 0
    terms = 0
    for first,n in batches(p):
        r = min(first%16,16-first%16)
        if not r:
            continue
        last = first+16*(n-1)
        assert last<p//2 and n>0
        terms += n
        distance = min(99*first%p,(-99*first)%p)+99*(last-first)
        sine = min(1,F(16*distance,5*p))
        den = h*sin_lower(F(r,16))*sin_lower(F(first,p))
        total += up(SCALE*n*(1+17*sine)/den)
    if h==1:
        total += 9*SCALE
    assert 2*terms+int(h==1)==15*h
    assert total<=LIMIT*SCALE
    return F(total,SCALE)

if __name__=="__main__":
    print("plane\tperiod\tnorm_milli_upper")
    for d in range(8):
        print(d,16**(d+1),up(1000*spectrum(d)),sep="\t")
