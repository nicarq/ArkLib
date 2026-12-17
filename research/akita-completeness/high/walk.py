"""Conditional sign counting for the flat prefix, with rank-truncated supports."""
from math import comb
from fractions import Fraction as F
from collections import defaultdict, Counter
from functools import lru_cache
import json

def digit(n):
    return (n+16)//32

def cost(x,first):
    return (69 if first else 70)*digit(-8*x)**2+10*digit(-7*x)**2

@lru_cache(None)
def weights(n,d,w):
    assert all(0<=i for i in w) and n<=len(w)
    result=[sum(u*comb(min(i+1,n),k)*comb(max(0,n-1-i),d-k)
                for i,u in enumerate(w)) for k in range(d+1)]
    assert sum(result)==sum(w)*comb(n,d)
    return result

def histogram(coef,d,quantum,counts,score):
    out=Counter()
    for total in range(d+1):
        s=2*total-d
        dp={0:{coef[0]*score(-s)//(quantum*counts):1}}
        for k in range(1,d+1):
            step={}
            for p in range(max(0,total+k-d),min(k,total)+1):
                v=coef[k]*score(2*(2*p-k)-s)//(quantum*counts)
                dest=defaultdict(int)
                for prev in (p-1,p):
                    for t,c in dp.get(prev,{}).items():dest[t+v]+=c
                step[p]=dest
            dp=step
        assert sum(dp[total].values())==comb(d,total)
        out.update(dp[total])
    assert sum(out.values())==2**d
    return out

def excess(a,b,target,step):
    items=sorted(b.items(),reverse=True)
    nxt=0
    cnt=mass=0
    total=0
    for x,num in sorted(a.items()):
        while nxt<len(items) and step*(x+items[nxt][0])>target:
            y,m=items[nxt]
            cnt+=m
            mass+=y*m
            nxt+=1
        total+=num*(mass*step+cnt*(x*step-target))
    return total

def band(n,thresholds):
    d=31
    counts=comb(n,d)
    assert counts<=2**98
    unit=64
    w=tuple([1,2,2,2]*32)
    coef=weights(n,d,w)
    a,b=[histogram(coef,d,unit,counts,lambda x:cost(x,first)) for first in [True,False]]
    cap=sum(w)*(cost(-31,True)+cost(-31,False))
    results=[]
    assert cap==sum(w)*sum(max(cost(x,f) for x in range(-31,32,2)) for f in [True,False])
    for threshold in thresholds:
        e=excess(a,b,threshold,unit)
        prob=F(e*counts**2,2**258*(cap-threshold))
        bits=prob.denominator.bit_length()-prob.numerator.bit_length()+1
        while prob>F(1,2**(bits-1)):bits-=1
        assert F(1,2**bits)<prob<=F(1,2**(bits-1))
        results.append(dict(threshold=threshold,sign_excess=e,lower_power=bits,
                            scaled_floor=int(prob*2**bits*10**6)))
    return dict(support_prefix=n,counts=counts,quantum=unit,cap=cap,classes=[len(a),len(b)],events=results)
def report():
    return [band(110,[850000]),band(78,[1208659]),band(70,[1300000])]

if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    print(json.dumps(report(),indent=1))
