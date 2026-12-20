"""L2 response energy of one cell pair with few dense cells and structured filler.

Run in a directory staged by slices/reconstruct.sh. Needs numpy.
Floating point: a measurement, not a certificate.
"""
import numpy as np
from math import comb
n,blocks=128,30
TAB=np.array([[float(comb(c,i)) for i in range(32)] for c in range(128)])
rng=np.random.default_rng(7)
def supports(m):
    out=np.zeros((m,blocks,n),dtype=np.float32)
    for b in range(blocks):
        need=np.arange(m)
        while len(need):
            pos=np.sort(np.argsort(rng.random((len(need),n)),axis=1)[:,:31],axis=1)
            ok=TAB[pos,np.arange(1,32)[None,:]].sum(axis=1)<2.0**98
            sg=rng.choice(np.array([-1,1],dtype=np.float32),size=(int(ok.sum()),31))
            out[need[ok][:,None],b,pos[ok]]=sg
            need=need[~ok]
    return out.reshape(m,blocks*n)
def matrix(cells):   # cells: (blocks,2,n)
    A=np.zeros((2,n,blocks*n),dtype=np.float32); k=np.arange(n)
    for b in range(blocks):
        for i in range(2):
            c=cells[b,i].astype(np.float32)
            for d in range(n): A[i,d,b*n:(b+1)*n]=np.where(d<k,-1,1)*c[(d-k)%n]
    return A.reshape(2*n,blocks*n)
w=np.tile(np.where(np.arange(n)%4==0,1,2),2).astype(np.float64)
def digits(z):
    z=z.astype(np.int64); x=((z+8)%16)-8; c=(z-x)//16; y=((c+8)%16)-8; h=(c-y)//16
    return x,y,h
src=np.fromfile("separate.source",dtype=np.int8).reshape(blocks,1024,n).astype(int)
dense=src[:,[5,517]]                     # (30,2,128) dense low-plane cells of a real witness
C=supports(30000)
def run(label,cells):
    z=np.rint(C@matrix(cells).T); x,y,h=digits(z)
    L=(x*x*w).sum(1); M=(y*y*w).sum(1); H=(h*h*w).sum(1)
    print(f"{label:46s} low {L.mean():7.0f}±{L.std():5.0f}  mid {M.mean():7.0f}±{M.std():5.0f}  high {H.mean():6.0f}  | low+mid max {(L+M).max():7.0f} mean {(L+M).mean():7.0f}  sd(z) {z.std():6.1f}")
print("generic reference: low 9632±561, mid 9632±560; each pair plays both roles in different columns")
for u in (60,30,16,8,4,2,1):
    cells=np.zeros((blocks,2,n),dtype=int); idx=[(b,i) for b in range(blocks) for i in range(2)][:u]
    for b,i in idx: cells[b,i]=dense[b,i]
    run(f"{u} dense real cells, rest zero",cells)
for u in (0,1,2,4,8):
    for label,fill in (("all entries 8",lambda: np.full(n,8)),("random {0,8}",lambda: 8*rng.integers(0,2,n)),("random {0,-8,8,16}",lambda: 8*rng.integers(-1,3,n)),("all entries 16",lambda: np.full(n,16)),("random {0,4}",lambda: 4*rng.integers(0,2,n))):
        cells=np.stack([np.stack([fill(),fill()]) for _ in range(blocks)])
        idx=[(b,i) for b in range(blocks) for i in range(2)][:u]
        for b,i in idx: cells[b,i]=dense[b,i]
        run(f"{u} dense cells, rest {label}",cells)
