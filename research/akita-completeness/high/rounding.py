"""Outward bounds for the cross term of the two balanced response planes."""
from fractions import Fraction as F
from math import ceil,comb,isqrt,factorial
from pathlib import Path
from functools import lru_cache
import json,sys
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'trio'))
from certificate import expu,root,pow2,bits
rho=F(319,500)
D=224*512
B=224*F(31,2)**2
OP=4*31**2*F(85,4)
TRACE=D*62*F(85,4)
L=11000000
Q=2**32-99
DEN=F(2**32,Q)**(64*128)
REC=F(1009,1000)
PENALTIES=((8,65),(7,81),(6,111),(5,180))
def sine_bound(k):
    y=F(3141*min(k,32-k),32000)
    return y-y**3/6+y**5/120-y**7/5040

def spectral():
    a={k:1/(2*sine_bound(k)) for k in range(1,32)}
    assert sum(a.values())<37
    for s in (1,-1):
        assert sum(a[k]*a[l] for k in range(1,32,2) for l in range(1,32,2)
                   if (k+s*l)%16==0)<83
    assert a[1]/8<rho and a[3]/8<rho**2
    assert F(1733,1000)**2>3
    return dict(saw_l1=37,matched_l1=83)

@lru_cache(None)
def projection(w,d):
    p=rho**4
    values=[]
    for e in range(d+1):
        n=max(0,w-4*e)//2
        values.append(sum(comb(n,j)*(1-p)**j*p**(n-j) for j in range(min(n,d-e)+1)))
    return root(max(values),2)
def cumulative(k):
    if k>=16:return 254
    r=15//k
    return 2*(930//(2*r*(31-r*k)))
def price(g):
    base=F(1,4)+F(1733,1000)*37**2*projection(31,2)
    assert (F(341,4)+1369*F(1733,1000)*projection(31,2))<86
    prev=0
    extra=0
    for k in range(g,17):
        cap=86 if k<=4 else min(86,83*F(1733,1000)*projection(2*k,2))
        extra+=(cumulative(k)-prev)*cap
        prev=cumulative(k)
    return ceil(2*(86+127*base+64+extra))
def rarity(g):
    if g==10:return 0
    return bits(F(254*comb(128,g)*2**g*comb(30,g-1),2**129))
def polynomial(a,c):
    def f(x):return 2*c-1+2*a+(2*a-c)*x+2*a*c*x*x
    assert c>F(1,4) and f(0)>0 and 2*a<c
    lo,hi=F(3),F(16)
    assert f(lo)<0<f(hi)
    for _ in range(22):
        mid=(lo+hi)/2
        if f(mid)<0:lo=mid
        else:hi=mid
    assert expu(hi-a*lo**2) < 1+lo+c*lo**2
    return [int(a*100),int(c*100),int(lo*10**5),ceil(hi*10**5)]

def upper(W):
    mean=ceil((root(F(W),2)+root(2*OP*152,2))**2+TRACE)
    drift=ceil(F(D,4)+37*projection(31,1)*root(F(D*mean),2))
    rows=[]
    for g in range(1,11):
        k=price(g)
        b=rarity(g)
        x=F(694,1000)*(218-b)
        v,A,C=min((F(a,100)*B*W+F(c,100)*k*mean,a,c) for a,c in PENALTIES)
        R=drift+ceil(2*root(x*v,2))
        H=ceil(F(W+L+2*R+isqrt(D*W)+1,1024))
        rows.append(dict(gap=g,bits=b,K=k,A=A,C=C,R=R,H=H))
    return dict(raw=W,second_moment=mean,drift=drift,high=max(r['H'] for r in rows),bands=rows)

def raw_for_high(t):
    h=1024*t
    return h+L-ceil(root(F(4*h*L),2))

def budget():
    assert DEN<F(1001,1000) and D==114688 and B==53816
    assert sum(F(694,1000)**k/factorial(k) for k in range(7))>2
    assert expu(F(-152))<pow2(-218)
    one=DEN*11*pow2(-218)
    sel=4096*REC*root(pow2(24)*one**11,12)+pow2(-6906)
    raw=4096*expu(F(-150))
    low=pow2(-207)+pow2(-6906)
    return dict(raw_bits=bits(raw),low_bits=bits(low),cross_bits=bits(sel),
                combined_bits=bits(raw+low+sel))

def reverse():
    t=1024*850000
    w0=t+L+ceil(root(F(4*t*L),2))
    d=upper(w0)
    r=max(row['R'] for row in d['bands'])
    limit=t+ceil(root(F(D*w0),2))+2*r
    assert w0==1077097727 and limit<996000000
    return dict(raw_if_both_small=w0,max_negative_cross=r,necessary_raw=limit,
                bands=[{k:row[k] for k in row if k!='H'} for row in d['bands']])

def report():
    results=dict(fourier=spectral(),penalties=[polynomial(F(a,100),F(c,100)) for a,c in PENALTIES],
        triangle_raw=raw_for_high(850000),new=upper(752500000),old=upper(1100000000),risk=budget(),reverse=reverse())
    assert results['new']['high']<=850000 and results['risk']['combined_bits']>=182
    assert results['old']['high']<=1208659
    return results

if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    print(json.dumps(report(),indent=1))
