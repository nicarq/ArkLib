from math import *
from statistics import mean
from itertools import product
q=2**32-99
M=224*170.5
center=224*85.5
y=[x*x-85.5 for x in range(-16,16)]
def mom(j):return mean(x**j for x in y)
def moments(d):
 e=.638**d
 m2=416*mom(2)
 m3=(32+96*8)*mom(3)
 m4=(32+96*16)*(mom(4)-3*mom(2)**2)+3*m2*m2
 return [1]+[u+e*M**j for j,u in enumerate([0,0,m2,m3,m4]) if j]
def cost(d,θ,U,mode):
 a=moments(d); y=θ*M
 z=sum(a[m]*θ**m/factorial(m) for m in range(4))+a[4]*(exp(y)-sum(y**m/factorial(m) for m in range(4)))/M**4
 b=lambda j:mean(exp(θ*j*i*i) for i in range(-16,16))
 t=3072*(4*log(2**32/q)+6*log(b(1))+18*log(b(2)))+θ*86016
 return ((U-512*center)*θ - 512*log(z) - mode*t-32768*log(2**32/q))/log(2)-12
for d in [22,24,26,28,30,32,45]:
 for mode in [0,1]:
  print(d,mode,[max((round(cost(d,i/1e6,U+mode*11100000,mode),2),i) for i in range(110,301,5)) for U in [10700000,10800000,10900000,11000000,11100000]])
print(moments(32))
