"""Exact outward bounds for U+T+P. Floating search only selects the parameters."""
from fractions import Fraction as F
from functools import lru_cache
from math import ceil,isqrt
import json
from mixing import lane,bits
from scan import point,grid,p,ROOT

def ceilrate(z,d):
    assert 0<=z<1
    return F(1,2**(bits(z)//d))

@lru_cache(None)
def image_factor(s):
    return p.t.tail.uniform_T_factor(s)

@lru_cache(None)
def anchor(b,i):
    if b<0:return p.variance_bound(i,-b)
    return p.t.tail.mgf(F(i,10**6),p.envelope(b,1))

def term(c,u,n,b,r,i):
    theta=F((r-1)*i,r*10**6)
    a=theta*(u-9805824-86016-896*n)/512
    density=2**(r-1)*5
    x=anchor(b,i)**(r-1)*image_factor(c*theta)**(6*r//c)
    decay=p.exp_down(a/2)**2
    assert (6*r)%c==0
    factor=p.up(x/decay**r)
    return density*factor**512*image_factor(r*theta)**(32*n)

def band(c,u,n,weak):
    total=F()
    last=0
    rows=[]
    for b in grid:
        if b>0:
            mass=F(1,2**last)
            last=b
        else:
            mass=min(F(1,2**last),12*p.challenge_mass(-b))
        _,r,i=point(b,c,u,n)
        z=term(c,u,n,b,r,i)
        if weak:z*=F(1,2**112)**(r-1)
        assert z<1 and bits(z)>6*r
        rate=ceilrate(64**r*z**9,10*r)
        total+=mass*rate
        rows.append(dict(b=b,r=r,i=i,uniform_bits=bits(z)//r,charged_bits=bits(mass*rate)))
    return total,rows

def report():
    assert 384*lane(6,9)<F(1,2**204)
    assert 32*lane(16,6)<F(1,2**112)
    assert 2*(1+F(1,512))**384<5
    assert (F(2**32,p.Q))**32768<2
    early=F(1009,1000)
    exceptions=early*p.rate(203)
    result=[]
    for c,u,h,w in [(1,23600000,1300000,1100000000),
                    (2,23700000,1200000,1000000000),
                    (3,23800000,1100000,900000000)]:
        assert u+h+49152<=24950000
        assert 11000000+w+2*isqrt(11000000*w)+2<=h*1024
        main,g=band(c,u,12,False)
        fallback,f=band(c,u-344960,11,True)
        charge=early*4096*(main+fallback)+exceptions
        union=charge+F(971,1000)**4096+sum(F(1,2**i) for i in [204,200,237,6906])
        result.append(dict(groups=c,threshold=u,high=h,raw=w,main_bits=bits(early*4096*main),
            fallback_bits=bits(early*4096*fallback),mixing_exception_bits=bits(exceptions),
            ideal_bits=bits(charge),joint_bits=bits(union),millionths_of_170=ceil(union*2**170*10**6),
            main=g,fallback=f))
    return result

if __name__=='__main__':
    if not __debug__:raise RuntimeError("assertions required")
    print(json.dumps(report(),indent=1))
