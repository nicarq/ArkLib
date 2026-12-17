"""Finite first-pass transfer and exact one-coordinate law for the L3 colex sampler."""
from collections import Counter
from fractions import Fraction as F
from math import comb, ceil
from functools import lru_cache
import json


def convolution(a,b):
    c = Counter()
    for x,p in a.items():
        for y,q in b.items():
            c[x+y] += p*q
    return c


def sign_factor(v):
    return Counter((v,-v))


def cylinders(n,w,limit):
    assert 1 <= limit <= comb(n,w)
    fixed = []
    while limit:
        p = max(j for j in range(w,n+1) if comb(j,w) <= limit)
        yield p,w,tuple(fixed)
        limit -= comb(p,w)
        if limit:
            fixed.append(p)
            n,w = p,w-1


@lru_cache(maxsize=64)
def row_law(coeffs,w=31,limit=2**98):
    levels = [Counter({0:1})] + [Counter() for _ in range(w)]
    ans = Counter()
    by_end = {}
    for n,k,fixed in cylinders(len(coeffs),w,limit):
        by_end.setdefault(n,[]).append((k,fixed))
    for n in range(max(by_end)+1):
        if n:
            pair = sign_factor(coeffs[n-1])
            for k in range(min(n,w),0,-1):
                levels[k].update(convolution(levels[k-1],pair))
        for k,fixed in by_end.get(n,[]):
            t = levels[k]
            for i in fixed:
                t = convolution(t,sign_factor(coeffs[i]))
            ans.update(t)
    assert sum(ans.values()) == limit * 2**w
    return ans


def scalar_law(polys,j):
    assert len(polys) == 12 and all(len(v)==128 for v in polys)
    assert 0<=j<128 and all(abs(x)<=16 for v in polys for x in v)
    law = Counter({0:1})
    for v in polys:
        row = tuple(abs(v[(j-k)%128]) for k in range(128))
        law = convolution(law,row_law(row))
    assert sum(law.values())==2**(129*12)
    return law


def split(z):
    r=(z+16)%32-16
    return r,(z-r)//32


def digit_law(polys,j):
    law = scalar_law(polys,j)
    out = Counter()
    for z,count in law.items():
        out[split(z) if -528<=z<=495 else None] += count
    return out


def first_hits(n,one_hit,pass_mass):
    assert 0<=one_hit<=pass_mass<=1
    if not pass_mass:
        return F(0)
    return one_hit*(1-(1-pass_mass)**n)/pass_mass


def selected_interval(single_pass_event,fail_upper):
    assert 0<=fail_upper<1 and 0<=single_pass_event<=1
    return (max(F(0),(single_pass_event-fail_upper)/(1-fail_upper)),
            min(F(1),single_pass_event/(1-fail_upper)))


def exposure_envelope(polys):
    assert len(polys)==12 and all(len(v)==128 for v in polys)
    return tuple(sorted((a for v in polys for a in sorted(map(abs,v),reverse=True)[:31]
                         if a), reverse=True))


@lru_cache(maxsize=512)
def envelope_failure(coeffs):
    if sum(coeffs)<=495:
        return F(0)
    signed=Counter({0:1})
    for b in coeffs:
        signed=convolution(signed,sign_factor(b))
    assert sum(signed.values())==2**len(coeffs)
    bounds=[]
    for threshold in [496,529]:
        if sum(coeffs)<threshold:
            bounds.append(F(0))
            continue
        count=tail=0
        best=F(1)
        for z,p in sorted(signed.items(),reverse=True):
            if z<threshold:
                best=min(best,F(tail-count*z,(threshold-z)*2**len(coeffs)))
            count += p
            tail += z*p
            if z<=0: break
        bounds.append(best)
    return min(F(1),sum(bounds))


def fixed_source(slots):
    assert len(slots)==5904
    full=slots+[(0,)*128]*240
    profiles=Counter(exposure_envelope(full[j::512]) for j in range(512))
    return max(sum(k) for k in profiles), min(F(1),128*sum(
        n*envelope_failure(k) for k,n in profiles.items()))


def hinge(b,target):
    if b*372 < target:
        return F(0),None
    values=[(b*(2*j-372),comb(372,j)) for j in range(186,373)]
    return min((F(sum(n*(x-t) for x,n in values if x>t),2**372*(target-t)),t)
               for t,_ in values if t<target)


def selection_bounds(b):
    p,x = hinge(b,496)
    q,y = hinge(b,529)
    u = 65536*(p+q)
    return dict(cap=b, hinge_thresholds=[x,y], failure_upper=str(u),
                tv_upper_ppb=min(10**9,ceil(u*10**9)),
                conservative_exhaustion_bits=None if u==0 else next((k*4096 for k in range(120,0,-1)
                                                 if u< F(1,2**k)),0))


def examples():
    assert comb(128,31).bit_length()==99
    inputs={'zero': (0,)*128, 'ones': (1,)*128,
            'twos': (2,)*128, 'fives': (5,)*128,
            'ordered': tuple(j%5 for j in range(128))}
    data={}
    for name,v in inputs.items():
        d=digit_law([v]*12,0)
        den=sum(d.values())
        marginal=Counter()
        for k,n in d.items():
            if k is not None:
                marginal[k[0]]+=n
        bound=selection_bounds(max(v))
        low=F(sum(n*r*r for r,n in marginal.items()),den)
        u=F(bound['failure_upper'])
        data[name]=dict(admissible_low_sq_submean_millionths=int(low*10**6),
                        zero_probability_lower_ppm=int(selected_interval(F(marginal[0],den),u)[0]*10**6),
                        zero_probability_upper_ppm=ceil(selected_interval(F(marginal[0],den),u)[1]*10**6),
                        available_low_digits=len(marginal))
    return dict(hinge=[selection_bounds(b) for b in range(1,7)],examples=data)


if __name__=='__main__':
    if not __debug__: raise RuntimeError("run with assertions enabled")
    print(json.dumps(examples(),indent=2))
