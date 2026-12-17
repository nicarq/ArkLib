from math import comb,log2
from fractions import Fraction as F
from functools import lru_cache
import packed as pk

@lru_cache(None)
def spectrum(n=128,k=31):
    from collections import Counter
    out=Counter()
    for a in range(n+1):
        for b in range(n-a+1):
            if a+b<k: val=0
            else: val=sum((-1)**i*comb(b,i)*comb(a,k-i) for i in range(k+1))
            out[abs(val)]+=comb(n,a)*comb(n-a,b)*2**(n-a-b)
    return out

@lru_cache(None)
def peak(copies,n=128,k=31,s=98):
    assert copies>=2
    return F(sum(c*x**copies for x,c in spectrum(n,k).items()),2**(2*n+s*copies))

