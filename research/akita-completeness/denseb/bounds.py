from fractions import Fraction as F
from math import ceil, comb, factorial, isqrt
from pathlib import Path
import json
import sys
from functools import lru_cache
from histogram import envelope

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'selection'))
from law import cylinders

def root(x):
    return isqrt(ceil(x)-1)+1 if x else 0

def ppm(x):
    return ceil(x*10**6)

@lru_cache(None)
def inclusion():
    singles=[0]*128
    pairs=[[0]*128 for _ in range(128)]
    for n,k,forced in cylinders(128,31,2**98):
        for i in (*range(n),*forced):
            singles[i]+=comb(n-(i<n),k-(i<n))
            for j in (*range(n),*forced):
                if j!=i:
                    count=(i<n)+(j<n)
                    pairs[i][j]+=comb(n-count,k-count) if k>=count else 0
    assert sum(singles)==31*2**98
    assert sum(map(sum,pairs))==30*31*2**98
    return max(F(max(singles),2**98)**2,F(max(map(max,pairs)),2**98))

def frobenius(cols,raw,repeat):
    sigma=F(85,4)
    extra=0
    diag=0
    for b in range(12):
        energy=sum(sum(r[b][1:]) for r in cols)
        n=sum(r[b][0] for r in cols)
        diag=max(diag,F(energy,2)+n*392*sigma)
        for a in range(12):
            factor=2 if b==a or (repeat and {a,b}=={6,7}) else 1
            inter=sum(r[b][0]*r[a][0] for r in cols)
            masked=sum(sum(r[b][1:]) for r in cols if r[a][0])
            extra+=2*4*sigma*factor*(F(7,16)*masked)
            extra+=2*sigma**2*1352*inter
    return F(raw,16)+128**2*extra,ceil(diag)

def variance(j,repeat):
    cols=j['columns']
    full,_=frobenius(cols,j['full'],repeat)
    window=cols[80:144]+cols[208:240]
    vmax=max(F(sum(sum(r[b][1:]) for r in window),2) for b in range(12))
    op=ceil(vmax)+root(F(j['part'],16))
    c=392*96
    suffix=2*128*c*op+128*127*c*c
    overlap=sum(sum(r[0] for r in row) for row in window)
    linear=2*4*F(85,4)*392*overlap*128**2
    noise=full-F(j['full'],16)
    fixed=F(j['other'],16)
    corner=F(j['full']-j['other'],16)
    upper=noise+linear+fixed+(root(corner)+root(suffix))**2
    sign=ceil(2*inclusion()*upper)
    trace=(1000+(80 if repeat else 0))*31**2*1352*F(1513,4)
    return dict(gram=ceil(full),op=op,suffix=suffix,overlap=overlap,
                sign=sign,trace=ceil(trace),total=ceil(sign+trace))

def score(j,repeat):
    cols=j['columns']
    n=sum(t[0] for row in cols for t in row)
    assert n==1000
    lo=hi=0
    for b in range(12):
        ns=sum(row[b][0] for row in cols)
        r=[F(sum(row[b][1+k] for row in cols),4) for k in range(4)]
        lo+=31*(2*sum(r)-max(r)+392*F(85,4)*ns)
        hi+=31*(2*sum(r)-min(r)+392*F(85,4)*ns)
    hi+=31*96*392
    v=variance(j,repeat)
    reject,rare,used,maxe=envelope(cols)
    q=4294967197
    s=128*5*(24 if repeat else 25)
    density=F(q,q-99*s)
    assert density<=F(10004,10000)
    assert F(q,q-99*7*128)*64+18*density<128
    rank=F(1,2**505)
    assert reject**4096<=F(1,2**512)
    exhaustion=F(1,2**512)
    table=[]
    for w in (1100000000,1122345803,1200000000,1250000000,1300000000,1350000000):
        delta=w-hi
        assert delta>0
        cantelli=F(v['total'],delta**2+v['total'])
        outside=rank+density*(rare+exhaustion+cantelli/(1-reject))
        table.append(dict(cap=w,first_excess_ppm=ppm(density*cantelli),
                          joint_success_lower_ppm=1000000-ppm(outside)))
    return dict(lo=lo.numerator//lo.denominator,hi=ceil(hi),
                second_moment=v,stdev_ceiling=root(v['total']),
                columns=used,max_column=maxe,density_ppm=ppm(density),
                histogram_exception_ppm=ppm(density*rare),max_reject_ppm=ppm(reject),
                estimates=table)

def main():
    result={}
    for b in range(3):
        j=json.loads((HERE/f'refined{b}.json').read_text())
        result[['repeated','distinct','sampled'][b]]=score(j,b==0)
    print(json.dumps(dict(inclusion_ppm=ppm(inclusion()),results=result),indent=2))

if __name__=='__main__':
    main()
