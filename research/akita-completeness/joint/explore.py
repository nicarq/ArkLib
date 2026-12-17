from math import *
from functools import lru_cache
from collections import Counter

@lru_cache(None)
def enum(n,m):
 if n==1:return {1:1}
 if m>=n//2:return {2*w:c for w,c in enum(n//2,m-n//2).items()}
 out=Counter()
 for w,c in enum(n//2,m).items():
  for i in range(n//2-w+1):
   out[w+2*i]+=c*2**w*comb(n//2-w,i)
 return dict(out)

def convolve(a,b,cut=64):
 c=Counter()
 for i,t in a.items():
  for j,s in b.items():
   if i+j<=cut:c[i+j]+=t*s
 return dict(c)

pair=max(comb(64-t,(31-t)//2)*2**t for t in range(1,32,2))
E={m:enum(128,m) for m in range(128)}
@lru_cache(None)
def stats(groups=4,evens=0):
 out={}
 for m in range(128):
  z=sum(E[m].get(i,0) for i in range(1,5))
  if not z: continue
  anyeven={0:1}
  for v in range(m+1,128):
   for i,n in E[v].items(): anyeven[i]=anyeven.get(i,0)+n
  fiber=min(2**m, pair*2**max(m-64,0))
  d={0:1}
  for i in range(groups):d=convolve(d,E[m] if i>=evens else anyeven)
  cnt=0
  out[m]={}
  for w,c in sorted(d.items()):
   cnt+=c
   out[m][w]=(cnt*fiber**groups*((z+31)//32),98*groups)
 return out

def bounds(n,e,b,verbose=False):
 st=stats(n,e)
 out={}
 for m in st:
  w=next((w for w,(num,d) in st[m].items() if num*2**(b+6)>2**d),66)
  out[m]=w
 if verbose: print(out)
 return out

rho=319/500
def error(n,e,b):
 v=bounds(n,e,b)
 result=[]
 for k in range(1,5):
  odd=0
  for m,w in v.items():
   if m==0:
    odd+=rho**w if k>=3 else (rho**(31*(n-e)) if k==1 else 0)
   elif k>=2:
    count2=E[m].get(2,0)
    count4=E[m].get(4,0)
    p2=2*count2/112**2
    p4=24*count4/112**4+12*count2/112**3
    odd+=rho**w*(p2+(p4 if k>=4 else 0))
  even=[0,1/341**2,0.000002,0.000004][k-1]
  result.append(odd+even)
 return result

mom=[sum((j*j-85.5)**k for j in range(-16,16))/32 for k in range(5)]
ms=[1,0,416*mom[2],800*mom[3],1568*(mom[4]-3*mom[2]**2)+3*(416*mom[2])**2]
M=38192
@lru_cache(None)
def g(t):
 a=lambda w:sum(exp(t*w*j*j) for j in range(-16,16))/32
 return (a(1)**6*a(2)**18)**6
def tail(err,u=22200000):
 def bits(t):
  x=t*M
  factor=[1,x,x*x/2,x**3/6,exp(x)-1-x-x*x/2-x**3/6]
  mg=sum(q*(ms[i]/M**i+([0]+err)[i]) for i,q in enumerate(factor))
  return t*(u-9805824-86016)*log2(e)-512*log2(mg*g(t))-12.1
 return max((int(bits(t/1e6)),t) for t in range(0,291,5))

if __name__=='__main__':
 for n,ev in [(4,0),(3,0),(3,1),(2,0),(2,1),(2,2),(1,0)]:
  print(n,ev)
  for b in [0,30,60,90,120,150,180,210]:
   a=error(n,ev,b)
   costs=[t[0]+b for t in [tail(a,u) for u in (22000000,22200000,22500000,23000000)]]
   print(b,' '.join('%.2g'%x for x in a),costs)
