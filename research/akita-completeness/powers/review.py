import csv
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import factorial
from pathlib import Path

from combine import DEN,GRID,LIMIT,PRICE

@lru_cache(None)
def tangent(g,t,k):
    scale=2**20
    a,b=0,scale*g
    while b-a>1:
        y=(a+b)//2
        if 2*k*y**3<=DEN*(g*scale-y)*scale**2:
            a=y
        else:
            b=y
    y=max(a,(g-t)*scale)
    u=2*k*y**3
    v=DEN*scale**3
    base=k*(4*g*scale-3*y)*y**3
    if u>=t*v:
        return base+DEN*t*t*scale**4-2*t*u*scale,scale**4
    return base*v-u*u*scale,scale**4*v

@lru_cache(None)
def verify_curve(u,t,k,cut,slope):
    assert u%50==cut%50==0 and k>0 and slope>=0
    fixed=PRICE[(u+cut)//50][1]
    for e,v in PRICE[(u+cut)//50+1:]:
        if v==fixed:
            continue
        g=e-u-49
        num,den=tangent(g,t,k)
        assert num>0 and slope*num>=(v-fixed)*den*GRID
    return fixed

def check_policy(r):
    a=b=0
    lines=Path(r["case"]+".policy").read_text().splitlines()
    assert len(lines)==512
    for line in lines:
        raw=line.split()
        tag=raw.pop(2)
        fixed,penalty,u,t,k,cut,slope,v,w=map(int,raw)
        assert tag in ("cap","raw","joint","mixed","middle")
        assert fixed==verify_curve(u,t,k,cut,slope)
        assert penalty*GRID>=slope*(DEN*v+k*w)
        a+=fixed
        b+=penalty
    assert (a,b)==(int(r["fixed"]),int(r["penalty"])) and a<LIMIT
    cost=F(200*b,199*(LIMIT-a))+F(199,200)**4096
    assert int(r["selected_ppm"])-1<cost*10**6<=int(r["selected_ppm"])

def vectors(data,r):
    bits=[]
    for i in range(128):
        for off in (r,r+512):
            row=0
            for b in range(30):
                start=(b*1024+off)*128
                word=sum((data[start+(i-j)%128]&1)<<j for j in range(128))
                row=(row<<128)|word
            bits.append(row)
    return bits

@lru_cache(None)
def discount(m):
    if m>35000:
        return 0
    return 10**15*1000**m//1001**m

def check_parity(name,r,degree):
    bits=vectors(Path(name+".source").read_bytes(),r)
    active=sum(any((x>>(128*b))%(2**128) for x in bits) for b in range(30))
    counts=list(map(int,Path(name+".par").read_text().splitlines()[r].split()))
    assert counts[:2]==[r,active]
    for d in range(1,degree+1):
        sums=[0]*3841
        factors={}
        for first in range(2):
            for rest in combinations(range(1,256),d-1):
                x=bits[first]
                i=first
                for j in rest:
                    x^=bits[(first+j)%256]
                    i=i*8+(first+j)%8
                if i not in factors:
                    factors[i]=32*sum(2**sum(((first+j+shift)%8)>=2 for j in (0,*rest))
                                      for shift in (0,2,4,6))
                sums[x.bit_count()]+=factors[i]
        for q,loss in enumerate((76,292)):
            total=0
            for h,v in enumerate(sums):
                if v:
                    m=max(0,245*h-765*active)*loss//1000
                    total+=v*discount(m)
            assert total*factorial(d)<=1000*d*448**d*counts[2*d+q]

if __name__=="__main__":
    with Path("results.tsv").open() as f:
        rows=list(csv.DictReader(f,delimiter="\t"))
    assert len(rows)==13
    for record in rows:
        check_policy(record)
    print("Checked every selected price step using rational tangents.",flush=True)
    for i,name in enumerate(("scatter6","field","scatter56","constant","alternating","dense")):
        check_parity(name,(341+i*55)%512,4 if i==0 else 3)
    print("Checked parity sums by independent enumeration of anchored subsets.")
