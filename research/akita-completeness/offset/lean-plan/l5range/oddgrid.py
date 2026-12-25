#!/usr/bin/env python3
"""Search for the constants of `odd_check` and `odd_positions` in L5Range.lean: the hazard
constants cp, cm at e^h = 73/72 with denominator 10^24, the bound c_hi on (31/128) kappa, and the
grid z_i with sqrt bounds a_i, exponents p_i/128 and bounds e_i on exp(p_i/128).
Input: /tmp/l5r/tlaw.txt, one line per shifted value v < 12100 holding
floor(2^1200 * Pr[X + U + 5984 = v]) for the three field rows and the offset under the shell,
dumped from `lawN` by `#eval`. Lean rechecks every constant exactly; this script only finds them.
Usage: python3 -I oddgrid.py"""
import math
from fractions import Fraction as F
d=[int(x) for x in open('/tmp/l5r/tlaw.txt').read().split()]
L=len(d); tl=[0]*(L+1)
for v in range(L-1,-1,-1): tl[v]=tl[v+1]+d[v]
ONE=tl[0]
P,Q=73,72
rho=F(P,Q)
def ceil_frac(x,D): return -((-x.numerator*D)//x.denominator)
# cp >= Tl(v)/G * rho^(v-8000) for all v; exact rationals on the truncated law, then pad
best=F(0); 
for v in range(0,L+1):
    if tl[v]==0: break
    val=F(tl[v],ONE)*rho**(v-8000)
    if val>best: best=val; bv=v
D=10**24
cp=ceil_frac(best*F(1000001,1000000),D); print("cp",cp,float(best),bv)
best=F(0)
for v in range(0,L+1):
    low=ONE-tl[v]
    if low==0: continue
    val=F(low,ONE)*rho**(3904-v)
    if val>best: best=val; bv=v
    if v>6000: break
cm=ceil_frac(best*F(1000001,1000000),D); print("cm",cm,float(best),bv)
kap=((rho**64+rho**-64)/2-1)/4096
c=F(31,128)*kap
chi=F(ceil_frac(c,10**15),10**15); print("c_hi",chi,float(c))
pre=128*F(25,12)**7*F(cp+cm,D); print("pre",float(pre))
EHI=F(27182818286,10**10)
S896=F(299333,10000); assert S896**2>=896
CAP=776026197
target=F(3845529,10**9)
lam_cap=target-F(9,10**6)
q=128
def gbound(z):
    a=F(math.isqrt(2*z*10**4)+1,100); assert a*a>=2*z
    Fi=(a/64+S896)**2
    x=chi*Fi
    p=ceil_frac(x,q)
    # r with exp(p/q)<=r : E^p <= r^q
    r=F(math.ceil(float(pre)*math.exp(p/q)*1.0005*10**12),10**12)  # g bound incl. pre, ~ digits
    e=F(math.ceil(math.exp(p/q)*1.0003*10**6),10**6)
    while not EHI**p<=e**q: e+=F(1,10**6)
    g=pre*e
    return a,Fi,p,e,g
grid=[CAP]; out=[]
while True:
    z=grid[-1]
    a,Fi,p,e,g=gbound(z)
    out.append((z,a,p,e,float(g)))
    need=g/lam_cap*CAP
    zn=int(math.ceil(need))
    if zn< 1000 or len(grid)>40:
        break
    # round up to nice
    k=10**max(0,len(str(zn))-3); zn=((zn+k-1)//k)*k
    if zn>=z: print("stuck",zn,z); break
    grid.append(zn)
for o in out: print(o)
print("64 g1", 64*out[-1][4], "limit 9e-6")
