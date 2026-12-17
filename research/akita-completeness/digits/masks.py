from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import comb
from pathlib import Path
import sys

from spectrum import up

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"selection"))
from law import cylinders

MASS = 2**640

def overlaps(n,k,count):
    p,w,fixed = list(cylinders(n,k,count))[-1]
    ceiling = sum(1<<x for x in fixed)+((1<<w)-1)*(1<<(p-w))
    assert ceiling.bit_count()==k if hasattr(int,"bit_count") else bin(ceiling).count("1")==k
    states = {(k,k,1,1,0):1}
    for i in reversed(range(n)):
        top = (ceiling>>i)&1
        nxt = Counter()
        for (a,b,u,v,h),weight in states.items():
            for x in range(max(0,a-i),1+min(a,top if u else 1)):
                for y in range(max(0,b-i),1+min(b,top if v else 1)):
                    nxt[a-x,b-y,u and x==top,v and y==top,h+x*y] += weight
        states = nxt
    result = Counter()
    for (a,b,u,v,h),weight in states.items():
        assert a==b==0
        result[h] += weight
    assert sum(result.values())==count**2 and result[k]==count
    return result

@lru_cache(None)
def pairs(d):
    if d==0:
        return (1,)
    counts = [0]*63
    if d==2:
        for h,weight in overlaps(128,31,2**98).items():
            for i in range(h+1):
                counts[31-h+2*i] += weight*comb(h,i)*2**(62-h)
    else:
        counts = [0]*(31*d+1)
        for i,a in enumerate(pairs(d-2)):
            for j,b in enumerate(pairs(2)):
                counts[i+j] += a*b
    assert sum(counts)==2**(129*d) and counts[0]==2**(129*d//2)
    return tuple(counts)

def laplace(d,z):
    assert 0<z<=1 and d%2==0
    u = [sum(comb(r,j)*z**((2*j-r)**2) for j in range(r+1))/2**r for r in range(d+1)]
    prod = MASS
    ratios = []
    for j in range(d):
        ratios.append(u[j+1]/u[j])
        peak = max(ratios)
        slope = max([0]+[(ratios[r]-z)/r for r in range(1,j+1)])
        peak_up = up(peak*MASS,1)
        value = 0
        for n,k,fixed in cylinders(128,31,2**98):
            mean = min(peak_up,up((z+31*j*slope/n)*MASS,1))
            value += comb(n,k)*mean**k*peak_up**len(fixed)
        prod = up(prod*value,2**98*MASS**31)
    return min(prod,MASS)

@lru_cache(None)
def dependent(d):
    if d==2:
        return pairs(2)
    cdf = [MASS]*(31*d//2+1)
    cdf[0] = MASS//2**129
    for i in range(50,256,2):
        z = F(i,256)
        bound = laplace(d,z)
        for j in range(len(cdf)-1):
            cdf[j] = min(cdf[j],bound)
            bound = up(bound*256**2,i*i)
            if bound>=MASS:
                break
    weights = tuple(x-y for x,y in zip(cdf,[0]+cdf))
    assert min(weights)>=0 and sum(weights)==MASS
    return weights
