"""Average over earlier histories without conditioning on reaching either search."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from math import ceil, exp, log, log1p, prod
from exterior import FIXED, REQUIRED, K, MU, S, c, ceildiv, price, shape, slots, verify

ADAPTIVE = {
    (49230,5,2,3):38, (49230,5,2,4):38, (49230,5,1,4):32, (44638,4,1,4):13,
    (54158,4,1,4):152, (44638,4,2,4):11, (44638,4,2,3):11, (44638,5,2,4):13,
    (44414,5,2,4):11, (44414,5,1,3):13
}
STATIC = {
    (49230,5,2):19, (49230,5,3):19, (44638,4,2):7, (54158,4,1):32,
    (44638,4,3):5, (44638,5,3):6, (44638,5,2):7, (44414,5,3):5,
    (44414,5,2):7, (44414,5,1):8
}
CAP = 7616
STEP = 50
SUPPORT = range(16,CAP+1,STEP)
RHO = F(101,100)


def coefficient(s):
    return STATIC[s[:3]] if s[2]==s[3] else ADAPTIVE[s]


@cache
def scaled(m,e):
    return ceildiv((1+price(m,e))*512*S,K)


@cache
def envelope(s):
    u,t,lo,hi = s
    weight = coefficient(s)
    penalties = tuple(weight*S*g**4//10**16 for g in range(0,76001,STEP))
    def upper(m,x):
        a = u+(t-m)*(x-MU)+STEP
        return max(scaled(m,a+STEP*i)-penalty for i,penalty in enumerate(penalties))
    base = 0 if lo==hi else max(upper(m,MU) for m in range(lo,hi+1))
    charges = []
    for x in SUPPORT:
        terms = [(t-m,upper(m,x)) for m in range(lo,hi+1)]
        y = max([0]+[ceildiv(a-base,n) for n,a in terms if n])
        assert all(base+n*y>=a for n,a in terms)
        charges.append(y)
    assert base>=0 and charges==sorted(charges)
    return base,tuple(charges)


@cache
def counts():
    out = [0]*len(SUPPORT)
    for i,n in enumerate(c.grid_counts()):
        out[ceildiv(min(i,CAP)-16,STEP)] += n
    assert sum(out)==2**512
    return tuple(out)


@cache
def exact_moment(s,z):
    a = 1+F(z,10**8)
    terms = sum(n*int(c.DYAD*c.dyadic(a,y,True))
                for n,y in zip(counts(),envelope(s)[1],strict=True) if n)
    return F(ceildiv(terms,2**512),c.DYAD)


@cache
def estimate(s,z):
    fees = envelope(s)[1]
    r = log1p(z/10**8)
    return r*fees[-1]+log(sum(n/2**512*exp((y-fees[-1])*r)
                             for n,y in zip(counts(),fees,strict=True)))


@cache
def bound(part,mass):
    def guess(z):
        return (log(RHO/mass)+sum(n*estimate(s,z) for s,n in part))/log1p(z/10**8)
    z = min((round(100*2**(i/4)) for i in range(-12,29)),key=guess)
    a = 1+F(z,10**8)
    limit = RHO*prod(exact_moment(s,z)**n for s,n in part)
    lo,hi = 0,1
    while mass*c.dyadic(a,hi,False)<limit:
        lo,hi = hi,hi*2
    while hi-lo>1:
        m = (lo+hi)//2
        if mass*c.dyadic(a,m,False)>=limit:
            hi = m
        else:
            lo = m
    assert mass*c.dyadic(a,hi,False)>=limit
    return z,hi


def aggregate(adaptive,mass,fourth):
    blocks = defaultdict(Counter)
    fixed = weights = 0
    for j in range(512):
        s = shape(j,adaptive)
        fixed += envelope(s)[0]
        weights += coefficient(s)
        for i in slots(j):
            if i not in (REQUIRED if adaptive else FIXED):
                blocks[i if 290<=i<294 else i//10][s] += 1
    assert len(blocks)==25
    assert sum(sum(part.values()) for part in blocks.values())==8*(210 if adaptive else 174)
    ceilings = [(b,*bound(tuple(sorted(part.items())),mass)) for b,part in sorted(blocks.items())]
    total = sum(v for b,z,v in ceilings)
    penalty = ceil(F(200,199)*weights*S*fourth/(10**16*mass))
    print("adaptive" if adaptive else "fixed",mass,fourth)
    print("group tilt and upper price",ceilings)
    print("constant groups response sum limit",fixed,total,penalty,fixed+total+penalty,512*S)
    return fixed+total+penalty < 512*S


def exceptions():
    assert c.DENSITY*c.TRANSFER < RHO
    cutoff = RHO*2400*F(sum(c.grid_counts()[CAP+1:]),2**512)
    reserve = F(42,10**8)+F(251,250*5864384)+F(1,10**9)+F(1,2**39)+F(1,2**77)
    print("cutoff, prior reserves in trillionths",ceil(cutoff*10**12),ceil(reserve*10**12))
    assert cutoff+reserve+F(1,2**30) < F(2,10**6)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    verify()
    exceptions()
    for adaptive,p in ((False,40),(True,125)):
        assert aggregate(adaptive,F(p,1000),12*10**12)
    assert aggregate(False,F(55,100),190*10**12)
