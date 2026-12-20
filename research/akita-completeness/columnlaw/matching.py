"""Pair sums that a matching bound needs for higher moments of the first harmonic.

Run in a directory staged by slices/reconstruct.sh. Needs numpy.
Floating point: a measurement, not a certificate.
"""
import sys, numpy as np
n,blocks=128,30
def rows(src,r):
    A=np.zeros((2,n,blocks,n),dtype=np.int64); k=np.arange(n)
    for b in range(blocks):
        for i in range(2):
            cell=src[b,r+512*i].astype(np.int64)
            for d in range(n):
                A[i,d,b]=np.where(d<k,-1,1)*cell[(d-k)%n]
    return A
def floor_shift(values,gap):
    # values: (..., n); remove the heaviest circular window of length gap
    ext=np.concatenate([values,values[...,:gap-1]],axis=-1)
    cs=np.cumsum(np.concatenate([np.zeros(values.shape[:-1]+(1,)),ext],axis=-1),axis=-1)
    win=cs[...,gap:]-cs[...,:-gap]
    return values.sum(axis=-1)-win.max(axis=-1)
def minimal_b(a,tmax,freq=1):
    t=np.arange(1,tmax+1,dtype=float)
    loss=1e9*(1-np.abs(np.cos(np.pi*freq*t/128)))
    return max(0,np.max((a*t*t-loss)/t**4))
def pair_sum(A,a,cross,B):
    total=0.0; least=np.inf
    for i in range(2):
        for j in range(i,2):
            x=A[i,0].astype(float)                      # (blocks,n)
            lags=np.arange(65 if i==j else n)
            Y=A[j,lags].astype(float)                   # (lags,blocks,n)
            w=np.where(lags%4==0,416.0,384.0)
            if i==j: w=np.where((lags==0)|(lags==64),w/2,w)
            for sign in (1,-1):
                v=sign*Y; s=x[None]+v
                F=a*(x[None]**2+v**2+cross*x[None]*v)-B*s**4
                vals=F.sum(axis=1)                      # (lags,n) by shift
                score=190*floor_shift(vals,2)+55*floor_shift(vals,7)
                keep=np.ones(len(lags),bool)
                if i==j and sign==-1: keep[0]=False     # cancellation
                least=min(least,score[keep].min())
                total+=(w*np.exp(-np.maximum(0,score)/1e12))[keep].sum()
    return total,least
src=np.fromfile(sys.argv[1]+".source",dtype=np.int8).reshape(blocks,1024,n)
print("check: second harmonic r=0 (expect 7.305 / least 7.367e12):",pair_sum(rows(src,0),400000,6,1000))
for label,r_pairs,tmax in (("fourth, first harmonic (paper constants)",2,64),("sixth",3,96),("eighth",4,128)):
    cross=2*(2*r_pairs-1)
    for a in (301000,250000,200000):
        b=120/8 if (r_pairs==2 and a==301000) else minimal_b(a,tmax)
        B=b*r_pairs**3
        res=[pair_sum(rows(src,r),a,cross,B) for r in (0,137,400)]
        print(f"{label}: a={a} b={b:.1f} cross={cross} B={B:.0f} -> pair sums {[round(x[0],4) for x in res]} least score/1e12 {[round(x[1]/1e12,2) for x in res]}  (main term 416)")
