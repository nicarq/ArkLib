"""Distribution bounds for the L3 sign Gram trace before and after support selection."""
from fractions import Fraction as F
from math import ceil
from collections import Counter
from pathlib import Path
import json
from spectrum import report as harmonics,density,sqrt,Q
from layout_check import report as geometry
from functools import lru_cache
B=31
MEAN=F(43,2)
SCALE=392*B
EPS=F(1,2**110)
EARLY=F(472,100000)+2**23*F(Q,2**64)+EPS

def response():
    rows=[]
    for i in range(6):
        for p in range(2):
            sites=[j for j in range(1024) if (3*j+p)//512==i]
            n=len(sites)
            k=sum(j<960 for j in sites)
            e=F(501,1000) if p==0 else F(247,100)
            f=F(501,1000) if p==0 else F(347,100)
            var=421 if not p else 479
            pair=k*(k-1)*e**2+(n*(n-1)-k*(k-1))*f**2
            radius=ceil(31*56*sqrt(52*(var*n+density*pair)))
            rows.append(dict(row=i,plane=p,n=n,seven=k,radius=radius))
    assert sum(r['n'] for r in rows)==2048
    return rows

def blocks(g):
    chunks=[]
    for b,indices in sorted(g.items()):
        counts=Counter((3312+80*b+8*r+k)//512 for r in indices for k in range(8))
        for row,n in sorted(counts.items()):
            radius=ceil(31*sqrt(52*density*104*F(1513,4)*n))
            chunks.append(dict(block=b,row=row,n=n,radius=radius))
    return chunks

def per_million(x):
    return int(x*10**6)
def law(z,g,tests):
    chunks=blocks(g)
    terms=z+chunks
    center=MEAN*SCALE*sum(r['n'] for r in terms)
    assert center.denominator==1
    radius=sum(r['radius'] for r in terms)
    groups=[]
    for t in tests:
        assert t<center
        prob=1-(radius/(center-t))**2-EARLY
        assert prob>0
        groups.append(dict(above=t,all_supports_ppm=per_million(prob),
                           first_raw_ppm=per_million(prob*3/97),
                           first_reject_or_high_ppm=per_million(prob*3/97-F(1,2**182)) if t>=996000000 else None))
    return dict(chunks=chunks,reference=int(center),rms=radius,lower=groups)
def report():
    harmonics()
    g=geometry()
    z=response()
    assert F(47198061,10**10)+F(15,10**10)<F(472,10**5)
    assert EARLY<F(6674,1000000)
    core=law(z,g['core'],[740000000,752500000,780000000])
    rich=law(z,g['rich'],[752500000,900000000,970000000,996000000,1000000000,1020000000])
    assert core['lower'][1]['all_supports_ppm']>=500000
    assert rich['lower'][3]['all_supports_ppm']>=500000
    return dict(early_ppm=ceil(10**6*EARLY),Z=z,core=core,rich=rich)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('requires assertions')
    print(json.dumps(report(),indent=1))
