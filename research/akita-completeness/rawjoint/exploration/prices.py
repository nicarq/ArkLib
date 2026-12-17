import sys
sys.path.insert(0,'../row4'); import ten as t
sys.path.insert(0,'../high'); import rounding as r
from math import *
from functools import lru_cache
@lru_cache(None)
def proxy(h,L):
 return exp(-L*(h+19152/t.M)+sum(n*max(log(sum(exp((max(i,16-i)**2)*L*w/t.M) for i in range(p,16,2))/8) for p in [0,1]) for n,w in [(32,1),(96,2)]))
def main(w=1.1e9):
 V=(sqrt(w)+sqrt(304*r.OP))**2+float(r.TRACE)
 p=0
 for b in t.r.grid:
  m=t.pow2(-p)
  if b>0:p=b
  else:m=min(m,t.r.p.challenge_mass(-b))
  bits=-log(float(m),2); k=r.price(1 if b>0 else -b)
  v2=float(t.raw(b)[2]/t.M**2 if b>0 else t.r.p.second(-b))
  best=[(1e10,)]*3
  for i in range(60,301,5):
   tilt=i/1e6; x=tilt*t.M;s=2*tilt/1025
   for a,c in [(0.5,.4),(.3,.4),(.18,.4),(.15,.40),(.10,.50),(.08,.65),(.07,.81),(.06,1.11),(.05,1.8)]:
    for h,L in [(.46,88),(.48,100),(.50,120),(.52,140),(.54,155),(.56,170),(.6,212)]:
     d=expm1(x*h)/(x*h)
     fr=(h*x-1+1)
     vx=1+x*.638**31+v2*(expm1(x*h)-x*h)/h**2
     if b>0:
      v=list(map(float,t.raw(b)))
      vx=min(vx,1+sum(v[j]*tilt**j/factorial(j) for j in range(1,4))+v[4]*(exp(x*h)-sum((x*h)**j/factorial(j) for j in range(4)))/(h*t.M)**4)
     rem=proxy(h,L)*exp(x*h-1)*x/(L-x)
     base=(214-bits)*log(2)
     for method in range(3):
      if method==0:
       y2=s*s*k*V/512
       ma=vx+rem*exp(1/(4*a))+d*sqrt(v2*x**2*y2)+exp(h*x)*c*y2
       score=(512*log(ma)+a*s*s*53816*w+base)/tilt
      elif method==1:
       R=2*sqrt(base*(a*53816*w+c*k*V))
       score=(512*log(vx+rem)+base)/tilt+2*R/1025
      elif method==2:
       if b<0:continue
       v2t=1+x*.638**31+v2*(expm1(2*x*h)-2*x*h)/h**2
       v2t=min(v2t,1+sum(v[j]*(tilt*2)**j/factorial(j) for j in range(1,4))+v[4]*(exp(2*x*h)-sum((2*x*h)**j/factorial(j) for j in range(4)))/(h*t.M)**4)
       y2=s*s*k*V/512
       var=min(d*sqrt(v2*x**2),sqrt(max(v2t-1+2*x*.638**31,0)))
       ma=vx+rem*exp(1/(4*a))+var*sqrt(y2)+exp(h*x)*c*y2
       score=(512*log(ma)+a*s*s*53816*w+base)/tilt
      best[method]=min(best[method],(round(score),i,h,a))
  print(b,*best)
main()
