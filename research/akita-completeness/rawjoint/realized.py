"""First and second raw moments with common masks, plus exact digit means."""
from collections import Counter,defaultdict
from functools import lru_cache
from fractions import Fraction as F
from math import comb,ceil,isqrt
from pathlib import Path
import sys,json
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'high'))
import prefix as p, walsh
from law import cylinders,split,convolution
@lru_cache(None)
def joint(n,w,limit):
    def mass(a,b):
        total=0
        for m,k,t in pieces:
            u={a,b}-set(t)
            if all(i<m for i in u) and k>=len(u):
                total+=comb(m-len(u),k-len(u))
        return total
    pieces=list(cylinders(n,w,limit))
    j=[[mass(a,b) for b in range(n)] for a in range(n)]
    assert all(sum(v)==v[i]*w for i,v in enumerate(j))
    assert sum(j[i][i] for i in range(n))==w*limit
    return j

@lru_cache(None)
def corr(x,y):
    n=len(x)
    return [[sum((2-int((i+k)%4==0))*z*y[(i-d)%n]*(1 if i>=d else -1)
                 for i,z in enumerate(x)) for d in range(n)] for k in range(4)]
def moments(cols,n=128,w=31,limit=2**98):
    assert n%4==0
    j=joint(n,w,limit)
    t=[j[k][k] for k in range(n)]
    tables=defaultdict(lambda:[[0]*n for _ in range(4)])
    for entry,mul in cols.items():
        for r,x in entry:
            for s,y in entry:
                if s<r:continue
                a=tables[r,s]
                v=corr(x,y)
                for b in range(4):
                    for i in range(n):a[b][i]+=v[b][i]*mul
    mn=mask=sign=0
    for (r,s),v in tables.items():
        if r==s:
            z=[v[k%4][0] for k in range(n)]
            mn+=sum(z[k]*t[k] for k in range(n))
            mask+=sum((j[k][l]*limit-t[k]*t[l])*z[k]*z[l] for k in range(n) for l in range(n))
        for k in range(n):
            for l in range(k+1 if r==s else 0,n):
                a=j[k][l]*limit if r==s else t[k]*t[l]
                sign+=4*a*v[k%4][(l-k)%n]**2
    assert mask>=0
    return F(mn,limit),F(sign,limit**2),F(mask,limit**2)

@lru_cache(None)
def signed(x):
    weights=walsh.signed_law(x)
    return Counter({i-len(weights)//2:w for i,w in enumerate(weights) if w})
@lru_cache(None)
def scalar(q):
    out=Counter({0:1})
    for y in q:out=convolution(out,signed(y))
    assert sum(out.values())==1<<(129*len(q))
    assert min(out)>=-528 and max(out)<=495
    r=u=h=0
    for v,n in out.items():
        a,b=split(v)
        r+=n*v*v
        u+=n*a*a
        h+=n*b*b
    return tuple(F(x,sum(out.values())) for x in (r,u,h))

def scenario(c):
    rows,d=p.run(c)
    cols=Counter(tuple((r,y) for r,y in enumerate(rows[j::512]) if any(y)) for j in range(512))
    mu,s,m=moments(cols)
    totals=[F()]*3
    for column,n in cols.items():
        if not column:continue
        for i in range(128):
            polys=tuple(tuple(abs(y[(i-k)%128]) for k in range(128)) for r,y in column)
            for l,z in enumerate(scalar(polys)):totals[l]+=z*n*(2-int(i%4==0))
    assert totals[0]==mu
    assert d['envelope']<=495
    return dict(source=d['sha256'],envelope=d['envelope'],raw_mean=ceil(mu),
                raw_sd=1+isqrt(int(s+m)),low_mean=ceil(totals[1]),high_mean=ceil(totals[2]),
                joint_mean=ceil(sum(totals[1:])),sign_variance=str(s),support_variance=str(m),
                exact_means=[str(x) for x in totals])
def report():
    return dict(original=scenario(p.audit.read('reachability/coins.json')),
                dependent=scenario(p.occupied.tape()[0]),flat=scenario(p.coins()))
if __name__=='__main__':
    if not __debug__:raise RuntimeError('requires assertions')
    print(json.dumps(report(),indent=1))
