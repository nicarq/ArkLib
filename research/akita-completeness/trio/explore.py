from math import *
from functools import lru_cache
@lru_cache(None)
def M(n,t):
    def L(w):return log(sum(exp(t*w*(u**2-85.5)) for u in range(-16,16))/32)
    return n*(192*L(1)+576*L(2))
def add(a,b):
    return max(a,b)+log1p(exp(-abs(a-b)))
ln2=log(2)
@lru_cache(None)
def row(n,k,bits):
    R=n*224*1023
    t=min(range(100,6001,5),key=lambda i: add(M(n,i/1e6),M(n,-i/1e6))-k*log(i/1e6))/1e6
    A=add(M(n,t),M(n,-t))+lgamma(k+1)-k*log(t)
    B=-bits*ln2+k*log(R)
    E=add(A,B)
    cap=1000*ceil(exp((E+205*ln2)/k)/1000)
    return R,t,A,B,E,cap
def calc(n,k,b,t):
    R,_,_,_,E,g=row(n,k,b)
    y=t*R
    err= (y if y<=k else log(k+1)+k*log(y)-lgamma(k+1))-b*ln2
    return add(add(add(M(n,t),M(n,-t)),err), t*g+E-k*log(g))
def run(cases):
    for a in cases:print(a,row(*a))
    @lru_cache(None)
    def tc(i):
        t=i/1e6
        return min((M(8,t)+calc(*cases[2],t)+2*l/100*calc(*cases[0],t*100/l)+(100-2*l)/100*calc(*cases[1],t*100/(100-2*l)),l) for l in range(20,38))
    for n,loss in [(3,0),(2,55),(1,118),(0,0)]:
        def group(i,l):
            h,l8=tc(i)
            t=i/1e6
            a=l/100
            b=2 if n>1 else 1
            h2=M(n,t*(1-a)/a*b) if n else 0
            u=(197-loss+4)*ln2+(1-a)*h+a/b*h2
            return round(u/((1-a)*t)+(24+n)*115808+(3-n)*344960*(n>0)),i,l,l8
        print(n,min(group(i,l) for i in range(150,1000,5) for l in (range(5,36) if n else [0])))
if __name__=='__main__':
 run([(2,92,574),(4,188,1086),(8,360,2200)])
