from pathlib import Path
import sys
import math
from collections import Counter
from functools import lru_cache
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'joint'))
from support import enum,convolve,E,pair

def valuation(x):
    return next((i for i in range(8) if sum(math.comb(j,i) for j in range(8) if x>>j&1)%2),8)

@lru_cache(None)
def packets(a):
    d=[Counter(),Counter()]
    for x in range(256):
        if any((x>>i)&(x>>(8-i))&1 for i in [1,2,3]):continue
        v=valuation(x)
        if v<a:continue
        w=2*x.bit_count()-(x&1)-((x>>4)&1)
        d[int(v==a)][w]+=1
    return d

@lru_cache(None)
def lanes(a,h):
    d={0:1}
    for i in range(16):
        d=convolve(d,packets(a)[int(i<h)],128)
    return d

def poly(m):
    a,r=divmod(m,16)
    out=Counter()
    for h,c in enum(16,r).items():
        for w,v in lanes(a,h).items():out[w]+=v*c
    return dict(out)

pack={m:poly(m) for m in range(128)}

def rank(m,w):
    k=128-m
    return max(0,(31*k+127)//128-w*k//128)

@lru_cache(None)
def mass(m,odd=True,sg=True):
    d=Counter(pack[m]) if odd else Counter({0:1})
    if not odd:
        for i in range(m+1,128):d.update(pack[i])
    cap=min(2**m,pair*2**max(m-64,0))
    return {w:x*cap*2**(31-(rank(m,w) if sg else 0)) for w,x in d.items()}

@lru_cache(None)
def hist(m,n,e,sg=True):
    d={0:1}
    for j in range(n):
        d=convolve(d,mass(m,j>=e,sg),64)
    return d

