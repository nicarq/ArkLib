"""Digit majorants with bounded Fourier norm on the prime field."""
from math import comb,factorial
from fractions import Fraction as F
from functools import lru_cache
import json
q=2**32-99
H=[(134217725,35,231),(4194304,46,230),(131072,21,237),
   (4096,20,238),(128,20,238),(4,20,238)]
def check():
    cert=[]
    acc=0
    for j,(h,a,b) in reversed(list(enumerate(H))):
        assert h>acc
        acc+=24*h
        assert acc<q
        delta=16*abs(F(1,32**(j+1))-F(h,q))*q+F(16*(32**j-1),31*32**j)
        margin=[]
        for i in range(17):
            x=F(314159,100000)*max(F(),i-delta)/32
            y=x-x**3/6+x**5/120-x**7/5040+x**9/362880-x**11/39916800
            margin.append(a+b*y**4-i*i)
        assert min(margin)>=0,(j,float(delta),float(min(margin)))
        cert.append([h,a,b,int(10**6*delta)+1,int(10**6*min(margin)),acc])
    return cert[::-1]
@lru_cache(None)
def envelope(u):
    from partial import expu,up
    v=sum(a for _,a,b in H)+4-F(1029,2)
    peak=expu((v+sum(b for _,a,b in H))*u)
    grid=expu(v*u)
    for _,a,b in H:
        x=u*b
        uniform=sum(x**j*comb(4*j,2*j)/(16**j*factorial(j)) for j in range(13))
        rem=up(expu(x)*x**13/factorial(13))
        grid=up(grid*(uniform+rem))
        peak=up(peak*(1+rem))
    return grid,peak
@lru_cache(None)
def harmonic(u):
    from partial import up
    a,c=envelope(u)
    b,d=envelope(2*u)
    return up(a**32*b**96+F(8,q**4)*c**32*d**96)
if __name__=='__main__':print(json.dumps(check(),indent=1))
