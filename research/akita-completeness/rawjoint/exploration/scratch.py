from math import *
import sys
sys.path.insert(0,'../../selection')
from law import cylinders
def b(r):
 a=1 if r%128==0 else abs(sin(pi*r/8)/(16*sin(pi*r/128)))
 u,v=[sqrt((1+a**(2*k))/2) for k in [1,2]]
 return sum(comb(n,k)*u**(31-k)*(v+(u-v)*min(n,32)/n)**k for n,k,p in cylinders(128,31,2**98))/2**98
def alpha(r):return 0 if r%16==0 else 1/(2*sin(pi*r/16)**2)*abs(sin(pi*r/16)/(16*sin(pi*r/256)))
for d in (6,7):
 print(d,[b(r)**(d/2) for r in [1,2,3,16,128]])
 print('mid',sum(alpha(r)*b(r)**(d/2) for r in range(1,256)))
 print('low',sum(.5/sin(pi*r/16)**2*b(16*r)**(d/2) for r in range(1,16)))
