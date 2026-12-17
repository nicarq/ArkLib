import csv
from fractions import Fraction as F
from math import comb
from pathlib import Path

from prices_all import layout
from integrate import Q,LIMIT,DEN,GRID,tariff,buckets,digest,ceildiv,up,up_sqrt

def root_ceil(x,k):
    if not x:
        return 0
    a,b=0,1<<((x.bit_length()+k-1)//k)
    while b-a>1:
        u=(a+b)//2
        if u**k>=x:
            b=u
        else:
            a=u
    assert (b-1)**k<x<=b**k
    return b

def column(n,choice):
    u,t,k,cut,v,w=choice
    mass={}
    total=1<<(512*n)
    penalty=second=0
    for e,count in buckets(n,u%50):
        a,slope=tariff(u+e,t,k,cut)
        b=ceildiv(slope*(DEN*v+k*w),GRID)
        penalty+=b*count
        second+=b*b*count
        mass[a]=mass.get(a,0)+count
    assert sum(mass.values())==total
    center=sum(x*y for x,y in mass.items())//total
    moments=[sum((x-center)**j*y for x,y in mass.items()) for j in range(9)]
    return center,moments,second*total-penalty*penalty

def aggregate(rows):
    vals,edges=layout()
    assert len(edges)==11 and len(rows)==512
    norms={2:0,4:0,8:0}
    sd_b=m=0
    for g in range(64):
        n=len(vals[g*8])
        total=1<<(512*n)
        d=F(Q,Q-99*128*n)
        z=[1]+[0]*8
        var=0
        for j in range(8*g,8*g+8):
            index,size,_,*choice=rows[j]
            assert (int(index),int(size))==(j,n)
            center,r,v=column(n,list(map(int,choice)))
            m+=center
            var+=v
            z=[sum(comb(i,k)*z[k]*r[i-k] for k in range(i+1)) for i in range(9)]
        assert z[0]==total**8
        sd_b+=up_sqrt(up(d*var/total**2))
        for i in norms:
            norms[i]+=root_ceil(up(d*z[i]/z[0]),i)
    return m,sd_b,*norms.values()

def estimate(center,sd_b,n2,n4,n8,a,b):
    h=LIMIT-center
    assert h>0
    delta=max(0,F(a-center,h))
    mean=F(200*b,199*h)
    sd=F(200*sd_b,199*h)
    u,v,w=(F(x,h) for x in (n2,n4,n8))
    tail=F(199,200)**4096
    four=mean*(1+delta+2*u*u)+sd*(u+2*v*v)+v**4+tail
    eight=mean*(1+delta+u*u+u*v*v+2*v**4)+sd*(u+v*v+v*w*w+2*w**4)+2*w**8+tail
    params=(delta,mean,sd,u,v,w)
    limits=[5000,9300,650,150000,200000,300000]
    assert all(x*10**6<=y for x,y in zip(params,limits,strict=True))
    return *(up(x*10**6) for x in params),up(four*10**6),up(eight*10**6)

def report():
    with open("prices.tsv") as f:
        rows=list(csv.DictReader(f,delimiter="\t"))
    print("case\tcenter\tpenalty_sd\tnorm2\tnorm4\tnorm8\tdelta_ppm\tmean_ppm\tsd_ppm"
          "\tu_ppm\tv_ppm\tw_ppm\tfour_ppm\teight_ppm")
    for row in rows:
        name=row["case"]
        path=name+".prices"
        assert digest(path)==row["prices_sha256"]
        values=aggregate([x.split() for x in Path(path).read_text().splitlines()])
        result=estimate(*values,int(row["a_hi"]),int(row["b_hi"]))
        print(name,*values,*result,sep="\t",flush=True)

if __name__=="__main__":
    report()
