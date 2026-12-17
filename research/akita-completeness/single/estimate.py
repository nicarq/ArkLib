from math import exp,log,log2,comb,ceil
from functools import lru_cache
from fractions import Fraction as F
rho=.638
def slots(k):
    if k>=31:return 254
    return min(254,2*min(930//(31-r*k)//r//2 for r in range(1,31) if r*k<31))
def cost(k,avg=0):
    return rho**(2*k)*(1 if not avg else (128+(416-128)*rho**(2*ceil(k/3)))/416)

def var(g,avg=0):
    if g==1:
        S=sum(2*cost(k,avg) for k in range(1,31))
    else:
        S=sum((slots(k)-(slots(k-1) if k>g else 0))*cost(k,avg) for k in range(g,31))
    return .001678+.19374*416/224**2*S+1/341**2+rho**31

def cap(h):
    def f(l):
        def avg(w):
            return max(sum(exp(l*w*(max(i,16-i)**2-85.5)/38192) for i in range(p,16,2))/8 for p in [0,1])
        return 32*log(avg(1))+96*log(avg(2))-l*h,l
    return min(f(l) for l in range(20,260,5))
@lru_cache(None)
def late(x,c):
    if not c:return 0
    def avg(w):
        return sum(exp(x/38192*c*w*i*i) for i in range(-16,16))/32
    return 6/c*(6*log(avg(1))+18*log(avg(2)))
@lru_cache(None)
def env(h,x):
    lval,l=cap_cached(h)
    return exp(lval+x*h)*x/(exp(1)*(l-x))
cap_cached=lru_cache(None)(cap)
@lru_cache(None)
def shape(c,u):
    return [(x,h,(x*(u-9805824-(86016 if c else 0))/38192/512-late(x,c)),1+x*.000001+env(h,x),(exp(x*h)-x*h-1)/h**2) for x in [i/10 for i in range(14,83)] for h in [i/1000 for i in range(470,564,3)]]
def goal(v,c,u):
    return max(((m-log(z+w*v))*512/log(2),x,h) for x,h,m,z,w in shape(c,u))
def band(g):
    if g>=14:return 0
    return max(0,129-log2(254*comb(128,g)*2**g*comb(30,g-1)))
if __name__=='__main__':
 for avg in [0,1]:
    for g in [1,2,3,4,5,6,7,8,10,14,31]:
        v=var(g,avg)
        print(g,round(v*1000,2),round(band(g)),[round(goal(v,c,u)[0]*.9+band(g)-13) for c,u in [(0,11000000),(2,22200000),(3,22250000)]])
