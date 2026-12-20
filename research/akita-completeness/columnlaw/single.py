"""Exhaustion bound if one p-th moment covered the whole column fluctuation.

Run in a directory staged by slices/reconstruct.sh. Needs numpy.
Floating point: a measurement, not a certificate.
"""
import sys, numpy as np
from math import gamma, pi, sqrt
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
import coupling as c
U=c.UNIT; N=c.N; L=c.PRICES
E=np.arange(38000,70001,50); BUF=np.arange(0,12001,250)
G=np.arange(0,142500-36000,50,dtype=float)
def gn(p,sd): return sd*(2**(p/2)*gamma((p+1)/2)/sqrt(pi))**(1/p)
def curve(base,p,wp):
    # single p-th moment of the whole fluctuation: excess <= fixed + r * |Y|^p, E|Y|^p <= wp^p
    best=np.full(len(E),float(N*U-base)); pen=np.maximum(G,1e-9)**p; M=wp**p
    for i,e in enumerate(E):
        prices=L[e//50+1:]
        for b in BUF:
            s=b//50; top=max(prices[s],base); tail=prices[s+1:]-top
            r=np.max(tail/pen[s+1:s+1+len(tail)])
            best[i]=min(best[i],top-base+r*M)
    return best/U
law=c.cell_law(); s4=np.convolve(np.convolve(law,law),np.convolve(law,law)); s5=np.convolve(s4,law)
def mean_charge(p,sd,allow,shift=0,image="indep"):
    tot=0
    for base0,sh,m,count in ((1.2,24898-224,5,80),(.56,25123-224,4,160),(.5,20309-224,5,32),(.49,20081-224,5,240)):
        base=int(round((base0 if allow is None else allow*base0/0.6234375)*U))
        cv=curve(base,p,gn(p,sd))
        if image=="indep": s=s5 if m==5 else s4; x=sh+shift+np.arange(len(s))
        else: s=law; x=sh+shift+m*np.arange(len(law))
        idx=np.ceil((x-E[0])/50).astype(int).clip(0)
        val=np.where(idx<len(cv),cv[idx.clip(max=len(cv)-1)],(N*U-base)/U)
        tot+=float(s@val)*count
    return tot/512
print("mean charge D in ppm and resulting exhaustion bound G*D/(1-a) in ppm (limit 4000); a = mean allowance")
for p in (4,6,8,10,12):
    for sd in (850,1000,1200):
        row=[]
        for a in (0.6234375,0.75,0.85,0.92):
            D=mean_charge(p,sd,a); row.append(f"a={a:.2f}: D={D*1e6:8.1f} H3<={1.009045*D/(1-a)*1e6+ (a**4096)*1e6:9.1f}")
        print(f"p={p:2d} sd={sd}: "+" | ".join(row))
print("robustness at p=8, sd=1000, a=0.85: centre shift and comonotone images")
for shift in (0,1500,3000):
    for image in ("indep","comono"):
        D=mean_charge(8,1000,0.85,shift,image); print(f" shift {shift} images {image}: D={D*1e6:.1f} ppm, H3<={1.009045*D/0.15*1e6:.1f} ppm")
