from math import comb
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
  w=next((w for w,(num,d) in st[m].items() if num*2**(b+6)>2**d),65)
  out[m]=w
 if verbose: print(out)
 return out

