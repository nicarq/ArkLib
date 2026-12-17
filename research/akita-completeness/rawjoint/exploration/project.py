from math import *
from fractions import Fraction as F
from time import time
def law(a,r=31,n=126):
    step=132
    off=max(map(abs,a))
    p=[1]+[0]*r
    for k,x in enumerate(a[:n]):
        for j in range(min(k+1,r),0,-1):
            p[j]+=(p[j-1]<<((off+x)*step))+(p[j-1]<<((off-x)*step))
    le=p[-1].to_bytes((2*r*off+1)*step//8+50,'little')
    num=(1<<step)-1
    def u(i):
        j=step*i
        return (int.from_bytes(le[j//8:j//8+18],'little')>>(j%8))&num
    b=[u(i+r*off)*(1+(i>0)) for i in range(r*off+1)]
    assert sum(b)==comb(n,r)*2**r
    return b
def counts(p,den,thr):
    j=len(p); q=z=0
    for i,x in enumerate(p):
        while j>0 and 4906*i*i+4970*(j-1)**2>thr*den:
            j-=1
            q+=p[j]
        z+=x*q
    return log2(z)-258 if z else -999
w=[1,2,2,2]*32
def proj(a):
    den=sum(x*x*y for x,y in zip(a,w))
    spec=sum(x*y for x,y in zip(a,w))
    c=[]
    for x,y in zip(a,w):
        c.append(spec)
        spec-=2*x*y
    g=gcd(*c)
    return [x//g for x in c],F(den,g*g)
for t in (0,0.25,.5,.75,1,1.25,1.5,2,2.5,3,4,6):
    a=[round(8*sin((i+.5)*pi/128)**t) for i in range(128)]
    c,den=proj(a)
    s=time()
    p=law(c)
    print(t,max(c),round(time()-s,2),*[round(counts(p,den,v),1) for v in (752500000,996000000,1100000000,1350000000)],flush=True)
