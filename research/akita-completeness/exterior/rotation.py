from collections import Counter
from functools import lru_cache
from math import comb
from pathlib import Path
import sys

BASE=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(BASE/"joint"))
import admission as old

N=372
GRID=4096
SCALE=512*10**9
TOTAL=2**(98*12)
D=2**100
U=256*126*N

def ceildiv(x,y):
    return -(-x//y)

def corrections():
    pairs=Counter()
    for n,k,f in old.cylinders(128,31,2**98):
        assert len(f)==31-k and n+len(f)<=128
        plus=95*(31-k)+max(0,126*k-31*n)
        minus=31*(128-n)+max(0,31*n-126*k)
        assert minus>=62
        pairs[minus,plus]+=comb(n,k)
    assert sum(pairs.values())==2**98
    return pairs

@lru_cache(None)
def mix():
    joint={(0,0):1}
    for _ in range(12):
        nxt=Counter()
        for (i,j),m in joint.items():
            for (lo,hi),w in corrections().items():
                if j+hi<=2100:
                    nxt[i+lo,j+hi]+=w*m
        joint=nxt
    marg=Counter()
    for (_,hi),w in joint.items():
        marg[hi]+=w
    assert marg==old.mixture()
    return joint

@lru_cache(None)
def hinge(g):
    assert 0<=g<=GRID and N==old.N and GRID==old.GRID and D==old.DYAD
    a=old.tail_mass(g,496,430)
    b=old.tail_mass(g,529,466)
    assert 0<=a<1 and 0<=b<1
    u=(a+b)*D
    assert u.denominator==1
    return u.numerator

def rate(energy):
    total=(TOTAL-sum(mix().values()))*D
    denom=128*256*N
    mean=GRID*31*energy
    for (lower,upper),w in mix().items():
        l=max(0,GRID*(31*energy-256*lower)//U)
        h=ceildiv(GRID*(31*energy+256*upper),U)
        assert 0<=l*denom<=mean<=h*denom<=GRID*denom
        if h==l:
            chord=hinge(h)
        else:
            chord=ceildiv((h*denom-mean)*hinge(l)+(mean-l*denom)*hinge(h),(h-l)*denom)
        total+=chord*w
    return min(SCALE,ceildiv(total*65536*10**9,TOTAL*D))

def table(step=125):
    rows=[]
    for e in range(0,172032,step):
        v=rate(e)
        rows.append((e,v))
        if v==SCALE:
            break
    assert rows[-1][1]==SCALE
    prior=SCALE
    for j in reversed(range(len(rows))):
        e,v=rows[j]
        prior=min(prior,v)
        rows[j]=(e,prior)
    return rows

if __name__=="__main__":
    for e,v in table():
        print(e,v)
