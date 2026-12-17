from fractions import Fraction as F
from math import ceil, comb, factorial, isqrt
from pathlib import Path
import json
import sys
from functools import lru_cache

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
    part,diag=frobenius(cols[80:144],j['part'],repeat)
    op=diag+root(part)
    c=392*64
    suffix=2*128*c*op+128*127*c*c
    upper=(root(full)+root(suffix))**2
    sign=ceil(2*inclusion()*upper)
    trace=(1000+(80 if repeat else 0))*31**2*1352*F(1513,4)
    return dict(gram=ceil(full),part=ceil(part),op=op,suffix=suffix,
                sign=sign,trace=ceil(trace),total=ceil(sign+trace))

def envelope(cols,u):
    rates=dict(tuple(map(int,row.split())) for row in (HERE/'rejection.txt').read_text().splitlines())
    budget=0
    used=0
    maxe=0
    for j,row in enumerate(cols):
        n=sum(r[0] for r in row)
        if n:
            used+=1
        mean=F(sum(sum(r[1:]) for r in row),4)+n*224*F(85,4)+224*(80<=j<144)
        sd=416*n*F(1513,4)
        e=mean+(root(2*u*sd)+F(2*85*u,3) if n else 0)
        cap=max(26000,ceil(e/500)*500)
        budget+=rates[cap]
        maxe=max(maxe,cap)
    reject=F(budget,512*10**9)
    rare=F(used,sum(F(u**i,factorial(i)) for i in range(100)))
    assert reject<F(1,2)
    return reject,rare,used,maxe

def score(j,repeat,u=16):
    cols=j['columns']
    n=sum(t[0] for row in cols for t in row)
    assert n==1000
    lo=hi=0
    for b in range(12):
        ns=sum(row[b][0] for row in cols)
        r=[F(sum(row[b][1+k] for row in cols),4) for k in range(4)]
        lo+=31*(2*sum(r)-max(r)+392*F(85,4)*ns)
        hi+=31*(2*sum(r)-min(r)+392*F(85,4)*ns)
    hi+=31*64*392
    v=variance(j,repeat)
    reject,rare,used,maxe=envelope(cols,u)
    q=4294967197
    s=128*5*(24 if repeat else 25)
    density=F(q,q-99*s)
    assert density<=F(10004,10000)
    assert F(q,q-99*7*128)*100<128
    rank=F(1,2**505)
    assert reject**4096<=F(1,2**4096)
    exhaustion=F(1,2**4096)
    table=[]
    for w in (996000000,1100000000,1122345803):
        delta=w-hi
        assert delta>0
        cantelli=F(v['total'],delta**2+v['total'])
        outside=rank+density*(rare+exhaustion+cantelli/(1-reject))
        table.append(dict(cap=w,first_excess_ppm=ppm(density*cantelli),
                          joint_success_lower_ppm=1000000-ppm(outside)))
    return dict(lo=lo.numerator//lo.denominator,hi=ceil(hi),
                second_moment=v,stdev_ceiling=root(v['total']),u=u,
                columns=used,max_column=maxe,density_ppm=ppm(density),
                histogram_exception_ppm=ppm(density*rare),max_reject_ppm=ppm(reject),
                estimates=table)

def main():
    result={}
    for b in range(2):
        j=json.loads((HERE/f'base{b}.json').read_text())
        result[['repeated','distinct'][b]]=score(j,b==0)
    print(json.dumps(dict(inclusion_ppm=ppm(inclusion()),results=result),indent=2))

if __name__=='__main__':
    main()
