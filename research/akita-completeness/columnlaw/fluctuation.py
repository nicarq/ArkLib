"""Simulate raw L2 proposals and report the law of one column's response energy.

Run in a directory staged by slices/reconstruct.sh. Needs numpy.
Floating point: a measurement, not a certificate.
"""
import sys, json, numpy as np
from math import comb, log2
from pathlib import Path
n,blocks=128,30
TAB=np.array([[float(comb(c,i)) for i in range(32)] for c in range(128)])
rng=np.random.default_rng(20261219)
def supports(m):
    out=np.zeros((m,blocks,n),dtype=np.float32)
    for b in range(blocks):
        need=np.arange(m)
        while len(need):
            pos=np.sort(np.argsort(rng.random((len(need),n)),axis=1)[:,:31],axis=1)
            rank=TAB[pos,np.arange(1,32)[None,:]].sum(axis=1)
            ok=rank<2.0**98
            sg=rng.choice(np.array([-1,1],dtype=np.float32),size=(int(ok.sum()),31))
            rows=need[ok]
            out[rows[:,None],b,pos[ok]]=sg
            need=need[~ok]
    return out.reshape(m,blocks*n)
def matrix(src,r):
    A=np.zeros((2,n,blocks*n),dtype=np.float32)
    k=np.arange(n)
    for b in range(blocks):
        for i in range(2):
            cell=src[b,r+512*i].astype(np.float32)
            for d in range(n):
                A[i,d,b*n:(b+1)*n]=np.where(d<k,-1,1)*cell[(d-k)%n]
    return A.reshape(2*n,blocks*n)
w=np.tile(np.where(np.arange(n)%4==0,1,2),2).astype(np.float64)
def digits(z):
    z=z.astype(np.int64)
    x=((z+8)%16)-8
    c=(z-x)//16
    y=((c+8)%16)-8
    h=(c-y)//16
    return x,y,h
def stats(name,v):
    m=v.mean(); c=v-m
    sd=c.std()
    norms={p:(np.abs(c)**p).mean()**(1/p) for p in (4,6,8)}
    g={4:3**.25,6:15**(1/6),8:105**.125}
    print(f"  {name:14s} mean {m:9.1f} sd {sd:7.1f} | norms p=4,6,8: "+" ".join(f"{norms[p]:7.1f}" for p in (4,6,8))+" | ratio to Gaussian "+" ".join(f"{norms[p]/(sd*g[p]):.3f}" for p in (4,6,8))+f" | max dev {c.max():.0f} ({c.max()/sd:.2f} sd)")
M=int(sys.argv[2]) if len(sys.argv)>2 else 100000
for fixture in sys.argv[1].split(","):
    src=np.fromfile(fixture+".source",dtype=np.int8).reshape(blocks,1024,n)
    for j in (10,300):
        A=[matrix(src,171*(j-d)%512) for d in range(3)]
        tot=[];parts=[[],[],[]]
        for _ in range(M//20000):
            c=supports(20000)
            z=[np.rint(c@a.T) for a in A]
            L=(digits(z[0])[0]**2*w).sum(axis=1)
            Mi=(digits(z[1])[1]**2*w).sum(axis=1)
            H=(digits(z[2])[2]**2*w).sum(axis=1)
            parts[0].append(L);parts[1].append(Mi);parts[2].append(H)
        L,Mi,H=(np.concatenate(p).astype(float) for p in parts)
        print(fixture,"column",j,"samples",len(L))
        stats("low",L);stats("middle",Mi);stats("high",H);stats("low+mid+high",L+Mi+H)
        print("  corr low/mid",np.corrcoef(L,Mi)[0,1],"low/high",np.corrcoef(L,H)[0,1],"mid/high",np.corrcoef(Mi,H)[0,1])
