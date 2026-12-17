from fractions import Fraction as F
from math import prod

from joint import ceildiv
from combine import LIMIT,digest

ROOTS=(79,410,646)
N=prod(1000-i for i in ROOTS)
TAIL=F(199,200)**4096

def choose(group):
    return min(group,key=lambda z:(z[0]+125*z[1],z[0],z[1]))

def envelope(x,y):
    u=1000*x
    d=prod(u-i for i in ROOTS)/N
    g=(1+d)*1000*(u*u-135*u+213284)/N
    assert g>=0 and 1-d*d==(1-x)*g
    return d*d+y*g

def ppm(v):
    return min(10**6,ceildiv(10**6*v.numerator,v.denominator))

def certificate(name,policy):
    path=name+".local"
    with open(path,"w") as f:
        for row in policy:
            print(*row,file=f)
    a=sum(t[0] for t in policy)
    b=sum(t[1] for t in policy)
    x=F(a,LIMIT)
    y=F(200*b,199*LIMIT)
    price=min(F(1),y/(1-x)) if x<1 else F(1)
    upper=envelope(x,y)
    assert price<=upper
    return name,a,b,ppm(price+TAIL),ppm(upper+TAIL),digest(path)
