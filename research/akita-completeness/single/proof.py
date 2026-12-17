"""Rational certificate for the single fresh row under the earlier offset law."""
from fractions import Fraction as F
from functools import lru_cache
from math import comb,ceil,factorial
from pathlib import Path
import sys,json
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'rank'))
from check import t,envelope,rate

rho=F(319,500)
M=38192
H=F(48,100)
L=100
ONE=F(1)
SQUARES=416
TOTAL=224
K0=52
Q=2**32-99
D=2**90
def up(v):return F(ceil(v*D),D)

def exp_down(x):
    assert 0<=x<=6
    return sum(x**i/factorial(i) for i in range(44))

def bins(k):
    if k>=16:return 254
    r=15//k
    return 2*(930//(2*r*(31-r*k)))

def challenge_mass(g):
    if g==9:return ONE
    return min(ONE,F(254*comb(128,g)*2**g*comb(30,g-1),2**129))

def frequency_mass():
    def inv(j):
        return F(2*(16-min(j,32-j))**2-171,341)
    def odd(j):
        return (inv(j%32)-inv((j+16)%32))/2
    return sum(odd(2*j)**2 for j in range(16))/16

def second(g):
    assert 1<=g<=9
    S=sum((bins(k)-(bins(k-1) if k>g else 0))*rho**(2*k) for k in range(g,17))
    standard=F(416,M**2)*sum((i*i-F(171,2))**2 for i in range(-16,16))/32
    aligned=F(416,224**2)*frequency_mass()*S
    return up(standard+aligned+rho**31+rho**62+F(1,341**2))

@lru_cache(None)
def mod16():
    def piece(w,p):
        return up(sum(t.tail.exp_upper(F(L*w*max(i,16-i)**2,M)) for i in range(p,16,2))/8)
    def largest(w):return max(piece(w,0),piece(w,1))
    return up(largest(1)**32*largest(2)**96/exp_down(L*(H+F(19152,M))/20)**20)

def cap(tau,g):
    x=tau*M
    assert 0<x<L
    u=t.tail.exp_upper(H*x)
    remainder=up(mod16()*u*F(3,8)*x/(L-x))
    return up(1+x*rho**31+second(g)*(u-1-H*x)/H**2+remainder)

@lru_cache(None)
def extra(i,c):
    return t.tail.uniform_T_factor(F(i*c,10**6))**(6//c) if c else ONE

@lru_cache(None)
def variance_bound(i,g):
    return cap(F(i,10**6),g)

def contraction(i,g,u,c):
    tau=F(i,10**6)
    shift=9805824+(86016 if c else 0)
    loss=t.tail.up(F(2**32,Q)**64)
    a=tau*(u-shift)/512
    return up(loss*extra(i,c)*variance_bound(i,g)/exp_down(a))

def point(g,u,c):
    i=min(range(85,166,3),key=lambda i:contraction(i,g,u,c))
    k=t.bits(contraction(i,g,u,c)**512)
    return i,k

def certificate(u,c):
    table=[]
    total=F()
    last=0
    for b in [16,32,40,44,46,48,49,50,51,52]:
        err=envelope(b,1)
        i,k=t.fixed(err,u,bool(c),c or 1)
        charge=rate(k)/2**last
        table.append(dict(method='fourth',band=b,theta=i,uniform=k,ideal_before_selection=t.bits(charge)))
        total+=charge
        last=b
    assert last==K0
    for g in range(1,10):
        i,k=point(g,u,c)
        m=min(F(1,2**last),challenge_mass(g))
        charge=m*rate(k)
        table.append(dict(method='variance',gap=g,theta=i,uniform=k,ideal_before_selection=t.bits(charge)))
        total+=charge
    return dict(u=u,groups=c,ideal_bits_4096=t.bits(total*F(1009,1000)*4096),
                ideal_bits_26=t.bits(total*F(1009,1000)*26),bands=table)

def report():
    t.tail.geometry()
    assert t.M==M and 224*F(171,2)==19152
    assert t.R==rho and t.MEAN==512*19152
    assert F(1,16*(3*F(3141,32000)-(3*F(3141,32000))**3/6))<rho**2
    assert all(bins(g)<=bins(g+1) for g in range(1,16))
    assert F(2,10**6)>rho**31>0 and frequency_mass()==F(2048,10571)
    out=dict(gap_counts=[bins(j) for j in range(1,17)],frequency_mass=str(frequency_mass()),
        proxy_upper=str(mod16()),variance_upper=[str(second(i)) for i in range(1,10)],
        cases=[certificate(u,c) for u,c in [(11000000,0),(22050000,1),(22150000,2),(22200000,2),(22250000,3)]])
    assert [r['ideal_bits_4096'] for r in out['cases']]==[207,177,177,186,176]
    return out

if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    print(json.dumps(report(),indent=1))
