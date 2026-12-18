"""A distribution on the relaxed variables. No inference about honest attainability."""
from fractions import Fraction as F
from math import ceil, floor
from exterior import FIXED, OPTIONAL, REQUIRED, K, MU, R, c, price, shape, slots, verify


def lower(excess, mass):
    grid = c.grid_counts()
    variance = F(sum((x-MU)**2*n for x,n in enumerate(grid)), 2**512)
    assert variance==104*1513
    b = c.cover()
    total = 0
    risk = F(0)
    active = 0
    for j in range(512):
        u,t,m,h = shape(j,False)
        assert m==h
        e = u+excess-9520*(96<=j<120)
        i = (6*e-m*R+50*(6-m))//(50*(6-m))
        assert 0<=i<len(b)-1
        slope = F(6*(b[i+1]-b[i]),50)
        intercept = (6-m)*b[i]+slope*F(6*e-m*R+(6-m)*50*(1-i),6)
        assert ceil(intercept)==price(m,e)
        total += intercept
        n = len(set(slots(j))-FIXED)
        assert n==t-m
        active += n
        risk += n*variance*slope**2
    assert active==8*174 and total>K
    excluded = F(active*16*99,2**32)
    loss = risk/(total-K)**2
    assert loss+excluded<1
    bound = mass*(1-loss-excluded)
    fourth = mass*excess**4
    print("excess, probability, fourth moment",excess,mass,fourth)
    print("affine lower sum/threshold ppm floor",floor(total*10**6/K))
    print("variance loss and invalid-word loss ppm ceilings",ceil(loss*10**6),ceil(excluded*10**6))
    print("joint failure ppm floor",floor(bound*10**6))
    assert bound>F(4316,10**6) and fourth<=625*10**10


def simultaneous():
    excess, mass = 6800,F(1,200)
    n = 300-len(REQUIRED)
    r = len(FIXED)-len(REQUIRED)
    assert (n,r,len(OPTIONAL))==(210,36,140)
    margin = sum(shape(j,True)[0]-9520*(96<=j<120)+excess-R for j in range(512))
    assert margin==281856 and c.cover()[1032]>c.cover()[1031]
    assert n<15**2 and r*len(OPTIONAL)<71**2
    risk = F(86**2*8*104*1513,margin**2)
    invalid = F(n*128*99,2**32)
    bound = mass*(1-risk-invalid)
    print("all designs excess, probability, fourth moment",excess,mass,mass*excess**4)
    print("mean margin sum, joint failure ppm floor",margin,floor(bound*10**6))
    assert mass*excess**4<12*10**12 and bound>F(44,10000)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    verify()
    lower(6100,F(44,10000))
    simultaneous()
