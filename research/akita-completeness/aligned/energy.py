from pathlib import Path
from fractions import Fraction as F
from math import ceil
from functools import lru_cache
from struct import iter_unpack
from collections import Counter
import json,sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'denseb'))
from bounds import variance,ppm,root
from histogram import rates
from next import q,Q,V,alpha,M,rho
D=1<<96
density=F(q,q-99*128*170)
assert 8*255*density<2**11
def expint(x,up):
    assert 0<=x<=40
    a,b=x.numerator,x.denominator
    v=y=D
    for i in range(1,193):
        v=(a*v+((b*i-1) if up else 0))//(b*i)
        y+=v
    return y+up*v
def lower(x):return F(expint(x,False),D)
def upper(x):return F(expint(x,True),D)
def tail_table(path):
    raw=[a+(b<<64) for a,b in iter_unpack('<QQ',path.read_bytes())]
    out={}
    for n in (1,2,3,4):
        v,raw=raw[:14336*n+1],raw[14336*n+1:]
        assert len(v)==14336*n+1 and 0<=v[-1]<10**7
        assert D>=v[0] and all(a>=b for a,b in zip(v,v[1:]))
        assert 0<=sum(v)-D*4816*n<10**12
        assert 0<=sum((2*i+1)*t for i,t in enumerate(v))-D*((4816*n)**2+n*104*1513)<10**17
        out[n]=v
    assert not raw
    return out
def rejection(cols,tails):
    grid=[(e,expint(3*rates[e],True)) for e in range(26000,60500,500)]
    assert all(b[1]>=a[1] for a,b in zip(grid,grid[1:]))
    prod=1
    maxe=0
    count=Counter()
    for j,col in enumerate(cols):
        n=sum(t[0] for t in col)
        count[n]+=1
        fixed=F(sum(sum(t[1:]) for t in col),4)-56*n+224*(80<=j<144 or 208<=j<240)
        assert fixed.denominator==1 and fixed>=0
        g=int(fixed)
        z=D
        last=value=0
        for e,cost in grid:
            value+=(cost-last)*z
            last=cost
            if e<g:continue
            z=tails[n][min(e-g,14336*n)] if n else 0
            if z<=1<<54:break
        maxe=max(maxe,e)
        assert z<=1<<54
        prod*=(value+D-1)//D
    assert sum(count.values())==512 and max(count)<=4
    def ok(r):
        s=(3*512*F(r,1000)-20)/64
        return prod<=D**(512-64)*expint(s,False)**64
    lo,hi=100,900
    assert ok(hi)
    while hi-lo>1:
        k=(hi+lo)//2
        if ok(k):hi=k
        else:lo=k
    reject=F(hi,1000)
    assert reject**4096<=F(1,2**512)
    return reject,maxe
def raw(j):
    cols=j['columns']
    s=variance(j,False)
    n=sum(t[0] for row in cols for t in row)
    assert 0<n<=1360 and n%8==0
    trace=ceil(n*31**2*1352*F(1513,4))
    v=s['sign']+trace
    h=31*96*392
    for b in range(12):
        r=[sum(row[b][1+k] for row in cols) for k in range(4)]
        h+=31*F(2*sum(r)-min(r),4)
    h+=31*n*392*F(85,4)
    return ceil(h),v
@lru_cache(None)
def plane_excess(t,margin,split,holes):
    v=F(json.loads((here.parent/'single'/'bounds.json').read_text())['variance_upper'][0])
    assert v<F(4862,10**6)
    coeff=1+F(split+1,1024)
    theta=t/(M*coeff)
    variance=88*416*alpha*V
    assert 2052*theta<3
    correction=variance*theta**2/(2*(1-2052*theta/3))
    factor=1+t*rho**31+v*(upper(t)-1-t)
    factor=F(ceil(factor*10**15),10**15)
    return F(ceil(10**19*factor**(512-holes)/lower(theta*margin-correction)),10**19)
def budget(h,v,reject,holes,split=11,t=F(8,5),margin=430000):
    price=density/(1-reject)
    cost=F(split+1,1024*split)
    meanX=(1+F(split+1,1024))*(9805824+38192*holes)+88*115248*alpha
    deviation=price*plane_excess(t,margin,split,holes)
    weights=11*224
    tv=F(8*q*q,Q)
    assert weights*1026*tv<1
    varP=11*416*alpha*V+(weights*1026)**2*tv
    meanP=11*115248*alpha+1
    e=24900000
    gap=e-49152-meanX-margin-cost*h-meanP
    if gap<=0:return dict(gap=int(gap),success_ppm=0)
    joint=(cost**2*price*v+varP)/gap**2
    fail_l4=1/lower(F(163,10**6)*(24980000-e))
    aff=density*1536**2*q**2*F(1,16**40)
    assert aff<F(1,2**74)
    remaining=F(1,2**501)+density*(F(512,2**42)+1/lower(F(20))+F(1,2**512))+aff
    error=joint+fail_l4+deviation+remaining
    return dict(split=split,tilt=str(t),margin=margin,gap=int(gap),joint_ppm=ppm(joint),image_plane_ppm=ppm(deviation),
                retry_ppm=ppm(fail_l4),other_ppm=ppm(remaining),success_ppm=10**6-ppm(error))
def analyze(j,tails):
    cols=j['columns']
    assert len(cols)==512
    planes=Counter()
    for b in range(12):
        for k,c in enumerate(cols):
            i=512*b+k-3312
            if c[b][0]:
                assert 0<=i<2400
                planes[i//8]+=1
    assert all(x==8 for x in planes.values())
    holes=sum(not any(x[0] for x in row) for row in cols)
    assert all(row[9]==[0,0,0,0,0] for row in cols)
    assert min(sum(row[b][0] for row in cols) for b in (6,7,8,10,11))>=40
    r,maxe=rejection(cols,tails)
    h,v=raw(j)
    return dict(fresh=len(planes),holes=holes,trace_upper=h,variance=v,stdev_upper=root(v),cap=maxe,reject_milli=int(1000*r),**budget(h,v,r,holes))
if __name__=='__main__':
    x=tail_table(Path(sys.argv[1]))
    for a in sys.argv[2:]:
        print(json.dumps(dict(case=Path(a).stem,**analyze(json.loads(Path(a).read_text()),x))),flush=True)
