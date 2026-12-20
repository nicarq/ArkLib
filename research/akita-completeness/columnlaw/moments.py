"""Charge with independent reference cells for a p-th moment of a given width.

Run in a directory staged by slices/reconstruct.sh. Needs numpy.
Floating point: a measurement, not a certificate.
"""
import sys, json, numpy as np
from math import gamma, pi, sqrt
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
import coupling as c
U=c.UNIT; N=c.N; L=c.PRICES
CAP=4710; V=12714
E=np.arange(38000,56001,50); BUF=np.arange(0,6001,250)
G=np.arange(0,142500-36000,50,dtype=float)
def penalty(p,k):
    # min over 0<=z<=min(g,CAP) of U z^2 + k (g-z)^p, coarse float grid (measurement only)
    out=np.zeros(len(G))
    for i,g in enumerate(G):
        z=np.linspace(0,min(g,CAP),400)
        out[i]=np.min(U*z*z+k*(g-z)**p)
    return out
def gauss_norm(p,sd): # ||N(0,sd)||_p
    return sd*(2**(p/2)*gamma((p+1)/2)/sqrt(pi))**(1/p)
def curve(base,p,ks,width_p):
    best=np.full(len(E),(N*U-base))
    for k in ks:
        pen=penalty(p,k); M=U*V+k*width_p**p
        for i,e in enumerate(E):
            prices=L[e//50+1:]
            for b in BUF:
                s=b//50; top=max(prices[s],base); tail=prices[s+1:]-top
                r=np.max(tail/pen[s+1:s+1+len(tail)])
                best[i]=min(best[i],top-base+r*M)
    return best/U
law=c.cell_law()
s4=np.convolve(np.convolve(law,law),np.convolve(law,law)); s5=np.convolve(s4,law)
# representative columns: (allowance, source centre u-224, m cells, fourth width)
cols=[(1200000000,24898-224,5,1408,80),(560000000,25123-224,4,1408,160),(500000000,20309-224,5,1291,32),(490000000,20081-224,5,1291,240)]
ks={4:(3,5,6,8,14),6:(1e-6,3e-6,1e-5,3e-5,1e-4),8:(1e-13,1e-12,1e-11,1e-10,1e-9)}
for p,scale in ((4,1.0),(4,0.89),(4,0.82),(6,1.0),(6,0.82)):
    tot=0
    for base,sh,m,w4,count in cols:
        sd=scale*w4/3**0.25; wp=gauss_norm(p,sd)
        cv=curve(base,p,ks[p],wp)
        s=s5 if m==5 else s4
        x=sh+np.arange(len(s)); idx=np.ceil((x-E[0])/50).astype(int).clip(0)
        val=np.where(idx<len(cv),cv[idx.clip(max=len(cv)-1)],(N*U-base)/U)
        ch=float(s@val); tot+=ch*count
        print(f"p={p} allowance {base/1e9} width_p {wp:.0f}: independent-cell charge {ch*1e6:.1f} ppm; at centre 45000: {cv[(45000-E[0])//50]*1e6:.1f} ppm")
    print(f"scale {scale} p={p} mean over 512 columns {tot/512*1e6:.1f} ppm (limit 1498)")
