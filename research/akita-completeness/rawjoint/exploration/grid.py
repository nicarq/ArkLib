from math import *
import sys
sys.path.insert(0,'../row4'); import ten as t
sys.path.insert(0,'../high'); import rounding as r
from functools import lru_cache
rho=.638
@lru_cache(None)
def proxy(h,L,sign):
 fn=max if sign>0 else min
 return exp(-L*(h+sign*19152/t.M)+sum(n*max(log(sum(exp(sign*fn(i,16-i)**2*L*w/t.M) for i in range(p,16,2))/8) for p in [0,1]) for n,w in [(32,1),(96,2)]))
def bins(k):
 if k==16:return 254
 n=30//k
 return 2*(930//(2*(31*n-k*n*(n+1)//2)))
def amend(k):
 return max(min(1,(.25+.75*rho**(2*k-3*b))*512/416)*.54**b for b in range(2*k//3+1))
def price(g):
 S=sum((bins(k)-(bins(k-1) if k>g else 0))*amend(k)*rho**(2*k) for k in range(g,17))
 standard=416/t.M**2*sum((i*i-85.5)**2 for i in range(-16,16))/32
 v2=standard+416/224**2*(2048/10571)*S+rho**31+rho**62+341**-2
 base=.25+1.733*37**2*float(r.projection(31,2))
 extra=sum((bins(k)-(bins(k-1) if k>g else 0))*(86 if k<=4 else min(86,83*1.733*float(r.projection(2*k,2)))) for k in range(g,17))
 return ceil(2*(86+127*base+64+extra)),v2
def main(w=1.1e9):
 V=1.15*w+304*81685*(1+1/.15)+float(r.TRACE)
 p=0
 for b in t.r.grid:
  m=t.pow2(-p)
  if b>0:p=b
  else:m=min(m,t.r.p.challenge_mass(-b))
  bits=-log(float(m),2); k,v2=price(1 if b>0 else -b)
  if b>0:
   v=list(map(float,t.raw(b)));v2=v[2]/t.M**2
  row=[]
  for sign in [1,-1]:
   best=(1e10,)
   for i in range(70,301,5):
    tilt=i/1e6; x=tilt*t.M;s=2*tilt/1025
    for a,c in [(1/6,1/3),(.2,.4)]:
     for h,L in ([(.45,78),(.46,88),(.47,94),(.48,100),(.49,110),(.50,120),(.51,130),(.52,140),(.54,155),(.56,170),(.6,212)] if sign>0 else [(.40,132),(.41,180),(.42,234),(.43,300),(.44,380),(.45,480),(.48,800)]):
      d=expm1(x*h)/(x*h)
      vx=1+x*.638**31+v2*(expm1(x*h)-x*h)/h**2
      vy=d*d*v2*x*x
      if b>0:
       v3=v[3]-(1-sign)*float(t.r.p.t.tail.moments([0]*4)[3])
       vx=min(vx,1+x*.638**31+v2*x**2/2+v3*tilt**3/6+v[4]*(exp(x*h)-sum((x*h)**j/factorial(j) for j in range(4)))/(h*t.M)**4)
       vy=min(vy,v2*x*x+v3*tilt**3+v[4]*(expm1(x*h)**2-(x*h)**2-(x*h)**3)/(h*t.M)**4)
      rem=proxy(h,L,sign)*exp(x*h-1)*x/(L-x)
      base=(209-bits)*.694
      y2=s*s*k*V/512
      ma=vx+rem*exp(1/(4*a))+sqrt(vy*y2)+exp(h*x)*c*y2
      score=(512*log(ma)+a*s*s*53816*w+base)/tilt
      best=min(best,(round(score),i,h,L,a))
   row.append(best)
  print(b,k,round(v2,6),row)
main()
