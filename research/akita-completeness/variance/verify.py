import csv
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import isqrt
from pathlib import Path

from integrate import Q,ROOT,LIMIT,DEN,GRID,SCALE,tariff,digest,square_cdf,up
from minors import mul,I
from review import verify_curve

def sqrt_upper(x):
    return isqrt(up(x)-1)+1 if x else 0

def check_minors(row):
    name=row["case"]
    raw=memoryview(Path(name+".source").read_bytes()).cast("b")
    @lru_cache(None)
    def project(b,j,s):
        start=128*(1024*b+j)
        return [(raw[start+k]+s*raw[start+64+k])%Q for k in range(64)]
    allowed=[{} for _ in range(10)]
    for line in Path(name+".free").read_text().splitlines():
        b,a,j=map(int,line.split())
        allowed[a][b]=j
        assert all(any(project(b,j,s)) for s in (I,Q-I))
    target={(a,b,c) for a,t in enumerate(allowed) for b,c in combinations(sorted(t),2)}
    assert len(target)==int(row["minors"])
    for record in Path(name+".minorpairs").read_text().splitlines():
        a,b,c,i,j,k=map(int,record.split())
        target.remove((a,b,c))
        assert i==allowed[a][b]
        for h,s in [(j,Q-I),(k,I)]:
            assert 0<=h<1024 and any(h//16==u//16 for u in allowed[a].values())
            x=mul(project(b,i,s),project(c,h,s),s)
            y=mul(project(c,i,s),project(b,h,s),s)
            assert x!=y
    assert not target and row["failed"]==row["unproved"]=="0"
    return {10*b+a for a,t in enumerate(allowed) for b in t}

@lru_cache(None)
def price(u,t,k,cut):
    a,s=tariff(u,t,k,cut)
    if u+cut>100000:
        assert (a,s)==(SCALE,0)
    else:
        assert verify_curve(u,t,k,cut,s)==a
    return a,s

def column(n,u,t,k,cut,v,w):
    cdf=square_cdf(n)
    mass=cdf[-1]
    r1=r2=r3=r4=b1=b2=0
    for mult in range(up(F(u,50)),up(F(u+len(cdf)-1,50))+1):
        end=mult*50-u
        count=cdf[min(end,len(cdf)-1)]-(cdf[end-50] if end>=50 else 0)
        if not count:
            continue
        a,s=price(mult*50,t,k,cut)
        b=(s*(DEN*v+k*w)+GRID-1)//GRID
        r1+=count*a
        r2+=count*a*a
        r3+=count*a**3
        r4+=count*a**4
        b1+=count*b
        b2+=count*b*b
    m=F(r1,mass)
    h=F(b1,mass)
    return (m,F(r2,mass)-m*m,h,F(b2,mass)-h*h,
            F(r4-4*m*r3+6*m*m*r2,mass)-3*m**4)

def control(row,available):
    name=row["case"]
    lines=Path(name+".offer").read_text().splitlines()
    assert len(lines)==512
    upper=[0,0]
    lower=F(0)
    means=[F(0),F(0)]
    errors=[0,0]
    for g in range(64):
        first=8*g
        needed={i for i in available if (414+i)%64==g}
        n=len(needed)
        d=F(Q,Q-99*128*n)
        group=[]
        for j in range(first,first+8):
            index,size,tag,*cost=lines[j].split()
            assert (int(index),int(size))==(j,n)
            assert tag in ("cap","raw","joint","shift","split")
            group.append(column(n,*map(int,cost)))
        for p in range(2):
            v=sum(x[2*p+1] for x in group)
            upper[p]+=up(v*d)
            means[p]+=sum(x[2*p] for x in group)
            errors[p]+=sqrt_upper(v*(d-1))
        v=sum(x[1] for x in group)
        fourth=sum(x[4] for x in group)+6*sum(x[1]*y[1] for x,y in combinations(group,2))
        assert fourth>=v*v
        lower+=max(0,(2-d)*v-sqrt_upper((d-1)*fourth))
    for i,z in enumerate("ab"):
        assert int(row[z+"_lo"])==int(means[i])-errors[i]
        assert int(row[z+"_hi"])==up(means[i])+errors[i]
        assert int(row["var_"+z])==upper[i]
    h=LIMIT-int(row["a_hi"])
    b=int(row["b_hi"])
    assert h>0
    sa,sb=map(sqrt_upper,upper)
    value=F(200*b*h+199*upper[0]+100*sa*(b+2*sb),199*h*h)+F(199,200)**4096
    assert up(value*10**6)==int(row["upper_ppm"])<10000
    return name,isqrt(int(lower)),sa,sb,int(row["a_hi"])+101*b

def main():
    folder=Path(__file__).resolve().parent
    with open("results.tsv") as f:
        rows=list(csv.DictReader(f,delimiter="\t"))
    assert len(rows)==13
    with open("spread.tsv","w") as out:
        print("case\tsd_a_lower\tsd_a_upper\tsd_b_upper\tmean_charge_upper",file=out)
        for r in rows:
            name=r["case"]
            for extension,key in [("free","free"),("minorpairs","minors"),("offer","offers")]:
                assert digest(name+"."+extension)==r[key+"_sha256"]
            available=check_minors(r)
            assert len(available)==int(r["images"])
            print(*control(r,available),sep="\t",file=out,flush=True)
    print("Rechecked",sum(int(r["minors"]) for r in rows),"projected pairs with polynomial products.")
    print("Verified",verify_curve.cache_info().misses,"distinct prices with rational tangents.")
    assert Path("spread.tsv").read_bytes()==(folder/"spread.tsv").read_bytes()

if __name__=="__main__":
    main()
