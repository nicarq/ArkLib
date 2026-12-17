"""Affine spans from clean triples and scalar-block Fourier bounds."""
import sys,json
from pathlib import Path
from math import ceil
from harmonic import harmonic,check
from functools import lru_cache
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'rawjoint'))
import ten_joint as prev
from ten_joint import t,F,up,root,pow2,expu,bits
q,Q=t.q,t.Q
MAX=t.MAX-t.BASE
def samples(r):
    return [i for i in range(1024) if 512*r<=3*i and 3*i+2<512*(r+1)
            and (i<224 or 432<=i<688)]
def fail(m):
    term=F(1)
    for j in range(1,33):
        term*=1/(1-pow2(-12*j))
    return term*pow2(-12*(m-32))
SPANS=F(1001,1000)*sum(fail(len(samples(r))) for r in [1,2])+pow2(-246)
@lru_cache(None)
def scalar(u):
    top=sum(expu(u*(a*a-F(3,2))) for a in [0,1,1,2])/4
    return up(F(2**32,q)*top*t.c.digit(u)**6)
@lru_cache(None)
def groups(u,k):
    x=F(128,k)*u
    s=F()
    a=k//4
    for i in [a,a+1]:
        n=4-k%4 if i==a else k%4
        if not n:continue
        base=up(scalar(x)**i*scalar(2*x)**(k-i))
        sec=up(scalar(2*x)**i*scalar(4*x)**(k-i))
        moment=up(base+F(8,Q)*root((q**k-1)*sec,2))
        s=moment**n if not s else s*moment**n
    return root(up(s),4)
@lru_cache(None)
def one(u):
    rate=F(465,10**6)
    clipped=[(up(harmonic(rate)*expu((u-rate)*MAX)),129)] if u>rate else []
    return min(clipped+[(groups(u,k),k) for k in (4,5,6,7)]+[(expu(u*MAX),0),(harmonic(u),128)])
def report():
    check()
    before=bits(SPANS)
    assert before>=245
    assert samples(1)==list(range(171,224))
    assert samples(2)==list(range(432,512))
    rates=[]
    for i in [10,25,50,75,100,150,200,225,250,300,400,600,800,1000]:
        z,k=one(F(i,10**6))
        rates.append([i,k,ceil(z*10**6)])
    tails=[]
    for j in [330000,360000,400000,425000,450000,500000,550000,600000,650000,680000]:
        def price(i):
            v,k=one(F(i,10**6))
            return up(v*expu(F(i,2*10**6)*(2*t.BASE-j))),i,k
        value,i,k=min(price(i) for i in range(120,851,5))
        tails.append([j,i,k,bits(value)])
    return dict(tails=tails,samples=[len(samples(i)) for i in [1,2]],span_failure=before,
                after_setup=bits(t.transfer(SPANS)),rates=rates)
if __name__=='__main__':print(json.dumps(report(),indent=1))
