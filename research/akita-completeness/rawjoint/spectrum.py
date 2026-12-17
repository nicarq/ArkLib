"""Outgoing Fourier envelopes for balanced base-16 digits of the L2 response."""
from fractions import Fraction as F
from math import ceil,comb,factorial,isqrt
from functools import lru_cache
from pathlib import Path
import sys,json
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'selection'))
from law import cylinders
S=2**80
pi0=F(3141592653589793,10**15)
pi1=pi0+F(1,10**15)
Q=2**32-99
density=F(10001,10000)
def up(x):
    assert x>=0
    return F(ceil(x*S),S)
def sqrt(x):
    assert x>=0
    if not x:return F(0)
    j=isqrt(ceil(x*S**2))
    return F(j+int(j*j<x*S**2),S)
def atan(n,k):
    return sum(F((-1)**j,(2*j+1)*n**(2*j+1)) for j in range(k))
def angle():
    assert pi0<16*atan(5,14)-4*atan(239,5)
    assert 16*atan(5,15)-4*atan(239,4)<pi1
@lru_cache(None)
def sine(k,n):
    k=min(k%n,n-k%n)
    x=pi0*k/n
    a=sum((-1)**i*x**(2*i+1)/factorial(2*i+1) for i in range(10))
    return F(int(a*S),S),up(a+x**21/factorial(21)+(pi1-pi0)*k/n)
@lru_cache(None)
def response(f):
    r=min(f%128,128-f%128)
    if not r:return F(1)
    a=up(sine(r,8)[1]/(16*sine(r,128)[0]))
    assert 0<=a<=1
    return a
@lru_cache(None)
def block(r):
    a=response(r)
    u,v=[sqrt((1+a**(2*k))/2) for k in [1,2]]
    z=0
    for n,k,pins in cylinders(128,31,2**98):
        assert len(pins)==31-k
        avg=v+(u-v)*F(min(n,32),n) if n else u
        z+=comb(n,k)*up(up(avg**k)*up(u**len(pins)))
    return min(F(1),up(z/2**98))
@lru_cache(None)
def phi(f,d):
    return sqrt(block(f%128)**d)
def lift(k):
    if k%16==0:return F(0)
    return up(sine(k,16)[1]/(16*sine(k,256)[0]))
def alpha(k):
    return up(F(1,2)/sine(k,16)[0]**2)
def report():
    angle()
    assert F(2**32,Q)**(2*7*128)<density
    assert sum((2*x*x-43)**2 for x in range(-8,8))==16*1513
    parity=abs(sum((2*x*x-43)**2*(-1 if x%2 else 1) for x in range(-8,8)))/F(64)
    stats=[]
    for d in (6,7):
        low=sum(alpha(k)*phi(k*16,d) for k in range(1,16))
        mid=sum(alpha(k)*lift(k)*phi(k,d) for k in range(1,256) if k%16)
        lo2=density*(F(1513,4)*(1+14*phi(16,d))+parity)
        hi2=density*F(1513,4)*(1+sum(lift(k)*phi(k,d) for k in range(1,256)))
        assert max(lo2,hi2)<=500
        assert low<F(501,1000) and mid<F(347 if d==6 else 247,100)
        stats.append(dict(blocks=d,low_ppm=ceil(10**6*low),middle_ppm=ceil(10**6*mid),
                          second_low=ceil(lo2),second_middle=ceil(hi2),
                          harmonic_ppm=[ceil(10**6*phi(k,d)) for k in [1,2,3,16,127,128]]))
    return dict(density_ppm=int(density*10**6),stats=stats)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('requires assertions')
    print(json.dumps(report(),indent=2))
