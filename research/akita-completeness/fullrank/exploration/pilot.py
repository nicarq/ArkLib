from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'coupling'))
from test_rows import D,partial,price,moment,B,MAX
from test_planes import charge,c1,c0
from functools import lru_cache
from math import log
@lru_cache(None)
def approx(i,y=8,band=16):
 t=D(i)/10**6
 r=D(y)/100
 u=t/(1-r/4)
 main,v,z=charge(band,1,u*1025/1024)
 fixed=9815400+108*115248+v/u*c0+D(11250000)/2048
 slope=D(1)/1024+z/u+c1*v/u+D(114688)/(2048*11250000)
 resp=512*(1-r/4)*main.ln()
 side=4*(16*(D(9)/8).ln()+moment(1,2*t/(1-r)).ln()/2)+8*(D(257)/256).ln()+moment(1,4*t/(1-r)).ln()/4
 p9=r*(32*(D(513)/512).ln()+moment(1,t/r).ln())
 return float(fixed),float(slope),[float(x/t) for x in [resp,moment(96,t).ln(),side*(1-r),p9,205*D(2).ln()]]
@lru_cache(None)
def four(i):return float(partial(4,D(i)/10**6,0,False).ln())
def p(i,version):
 t=i/10**6
 def fun(w):
  v=2*t/w
  if version==1:m=min(price(D(str(v)),k) for k in (5,6,7,128))
  if version==2:m=price(D(str(t/w)),128)*2
  if version==3:m=0
  if version==4:m=price(D(str(v)),128)-45
  if version==5:m=price(D(str(v)),128)-80
  return ((1-w)*four(round(i/(1-w)))+w*max(0,float(m)))/t
 if version==0:return 0,0
 if version==3:return four(i)/t,0
 return min((fun(w/100),w) for w in range(10,65,5))
if __name__=='__main__':
 for i in [100,110,120,130,140,150,160,170,180,190,200,210,220,230]:
  f,s,l=approx(i)
  d=sum(l)+f
  print(i,round(s*10**6,2),[round(n/1e3) for n in l],round(d/1e3),[(round((d+a)/1000),w) for a,w in [p(i,k) for k in [1,2,3,4]]],flush=True)
