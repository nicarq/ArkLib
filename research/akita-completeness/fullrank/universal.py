"""Integrate the one-sided exponential envelope for L4 exhaustion, with no Gram hypothesis."""
import json
from math import ceil
from functools import lru_cache
import pricing as p
from pricing import F,up,bits,pow2
CAP=776026197
RATIO=F(3102821,100000)
ALPHA=F(12,25)
LIMIT=24980000
L=7*57344

def encoding(energy):
    r=F(10213,10000)
    def cosh(x):return (r**x+r**-x)/2
    a=(cosh(32)-1)/(32**2*7*128)
    seven=256+F(energy,L)*((1+a*L)**217-1)
    suffix=1+F(256,128)*RATIO*(cosh(62)-1)/62**2
    return ceil(10**9*128*(r**-2016+r**-2081)*seven*suffix/ALPHA**7)

@lru_cache(None)
def constants():
    err=encoding(LIMIT)
    eta=pow2(-79)
    slope=RATIO/CAP
    slack=1-eta-F(err,10**9)-slope*LIMIT
    assert slack>0 and 4096*slope>F(163,10**6)
    assert 512*2+7*(12+12*8)==1780<7*256
    assert 1780+192==1972<=8*256
    assert 7*31*32+62<2**30
    return dict(limit=LIMIT,encoding_ppb=err,trial_slack_ppb=int(slack*10**9),rate_ppb=int(4096*slope*10**9))

def choice(n,a,e,idx):
    i,y,w=p.choice(n,a,e,idx)
    if i>163:return 162,8,21
    return i,y,w

def report():
    info=constants()
    table=list(p.prepare(choice))
    assert max(line[5] for line,*_ in table)<=163
    cases=[]
    for b in (985044,1087900,1100000,1105000,1110000,1115000,1120000):
        limit=LIMIT-49152-b
        v,q=p.energy(table,limit,b==1087900)
        extended=up(v+pow2(-200)+pow2(-237))
        cases.append(dict(budget=b,limit=limit,raw=b//p.RATE,bits=bits(extended),
                     ppm=ceil(extended*2**170*10**6),d996=(b-985044)*2//2051,
                     d1100=(b-1087900)*2//2051 if b>=1087900 else None,charge=q))
    return dict(constants=info,terms=len(table),cases=cases)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('requires assertions')
    print(json.dumps(report(),indent=1))
