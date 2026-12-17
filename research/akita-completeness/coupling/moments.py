"""Quadratic scores under a scalar restriction on the same random signs."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from functools import lru_cache
from math import ceil
import json
def walsh(forms,weights):
    n=len(forms[0])
    assert all(len(v)==n for v in forms) and len(weights)==len(forms)
    assert all(w>=0 for w in weights)
    coeff=Counter()
    for v,w in zip(forms,weights):
        for j,y in enumerate(v):
            coeff[0]+=w*y*y
            for k in range(j):
                coeff[(1<<j)|(1<<k)]+=2*w*y*v[k]
    return {s:c for s,c in coeff.items() if c}

def square(poly):
    r=Counter()
    for x,a in poly.items():
        for y,b in poly.items():
            r[x^y]+=a*b
    return {s:c for s,c in r.items() if c}
def restricted(forms,weights,direction):
    n=len(direction)
    assert n==len(forms[0])
    @lru_cache(None)
    def law(marked):
        v={0:1}
        free=Counter(map(abs,direction))
        for j in marked:
            free[j]-=1
        for h,x in [(1,j) for j in free.elements()]+[(-1,j) for j in marked]:
            nxt=Counter()
            for z,m in v.items():
                nxt[z+x]+=m
                nxt[z-x]+=h*m
            v=nxt
        return v
    result=defaultdict(lambda:[0,0,0])
    p=walsh(forms,weights)
    for i,f in enumerate(({0:1},p,square(p))):
        lump=Counter()
        for mask,c in f.items():
            key=[]
            while mask:
                k=direction[(mask&-mask).bit_length()-1]
                mask&=mask-1
                if not k:c=0
                if k<0:c=-c
                key.append(abs(k))
            lump[tuple(sorted(key))]+=c
        for key,c in lump.items():
            if c:
                for z,m in law(key).items():
                    result[z][i]+=m*c
    return {z:v for z,v in result.items() if v[0]}

def interval(cell,t):
    n,a,b=cell
    if not n:return 0,0
    d=b*n-a*a
    assert d>=0
    if a<=t*n:
        return 0,n*d//(d+((t+1)*n-a)**2)
    return ceil(F(n*(a-t*n)**2,d+(a-t*n)**2)),n

def coupled(forms,weights,low,high,t):
    n=2**len(forms[0])
    p=walsh(forms,weights)
    lo,hi=interval([n,p.get(0,0)*n,square(p).get(0,0)*n],t)
    cells=[]
    accepted=[]
    for v in sorted(set(tuple(x) for x in forms)):
        z=restricted(forms,weights,v)
        c=[interval(y,t) for x,y in z.items() if not low<=x<=high]
        cells.append((sum(x for x,y in c),sum(y for x,y in c)))
        passed=[interval(y,t) for x,y in z.items() if low<=x<=high]
        lo=max(lo,cells[-1][0]+sum(x for x,y in passed))
        hi=min(hi,cells[-1][1]+sum(y for x,y in passed))
        accepted.append(sum(y for x,y in passed))
    return (max(0,lo-sum(y for x,y in cells)),min(min(accepted),hi-max(x for x,y in cells)))

def sign_pair(forms,weights,low,high,t):
    from itertools import product
    a=Counter()
    for r in product([-1,1],repeat=len(forms[0])):
        z=[sum(x*y for x,y in zip(r,v)) for v in forms]
        w=sum(x*x*y for x,y in zip(z,weights))
        ok=all(low<=x<=high for x in z)
        rev=all(low<=-x<=high for x in z)
        a['total']+=1
        a['pass']+=ok
        a['upper']+=w>t
        a['selected_upper']+=ok and w>t
        a['double_fail_upper']+=not(ok or rev) and w>t
        a['double_pass_upper']+=ok and rev and w>t
    assert 2*a['selected_upper']==a['upper']+a['double_pass_upper']-a['double_fail_upper']
    return a

if __name__=='__main__':
    a=[[1]*8,[1,-1]*4,[1,1,-1,-1]*2]
    w=[8,1,1]
    print(json.dumps([dict(t=t,exact=sign_pair(a,w,-6,5,t),interval=coupled(a,w,-6,5,t))
                      for t in (40,120,200,256,300,320,400)],indent=1))
