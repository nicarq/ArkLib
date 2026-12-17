from pilot import *
from test_rows import p as cp, val
from functools import lru_cache
t=cp.t
@lru_cache(None)
def logfour(u,kind):
 z=cp.F(u,10**6)
 def meas(k,v):
  return t.compare(z,4,6,k,v,v)
 total=meas(22,cp.F(1))+meas(11,t.BAD*2**22)
 for k,f in [(7,0),(5,37),(3,53)]:
  if kind==1:total+=meas(k,t.BAD/2**f)
  if kind==2:total+=meas(k+4,t.BAD/2**f)
 if kind==3:total=meas(22,cp.F(1))
 if kind==4:total=meas(32,cp.F(1))
 return log(total.numerator)-log(total.denominator)
@lru_cache(None)
def logtwo(i,boost):
 s=D(i)/10**6
 if not boost:return min(price(s,k) for k in (5,6,7,128,129))
 return max(0,min(price(s,k) for k in (5,6,7,128,129))-boost)
def run(i,kind,boost=0):
 u=i/10**6
 def fun(w):
  m=logtwo(round(2*i/w),boost)
  return ((1-w)*logfour(round(i/(1-w)),kind)+w*float(m))/u
 return min((fun(w/100),w) for w in range(10,60,5))
if __name__=='__main__':
 for i in [115,120,125,130,135,140,145,150,155,160,165,170,175,180,185]:
  f,s,l=approx(i)
  d=sum(l)+f
  print(i,round(d/1e3),[(round((d+a)/1000),w) for a,w in [run(i,1),run(i,2),run(i,3),run(i,4),run(i,1,35)]],flush=True)
