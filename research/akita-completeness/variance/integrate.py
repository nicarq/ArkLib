import csv
import sys
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path

from access import Q,layout

ROOT=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(ROOT/"harmonics"))
from policies import ADVANCED,menu
from joint import charges,ceildiv,up_sqrt
from combine import DEN,GRID,LIMIT,PRICE,SCALE,digest,opening_inputs,inverse,read
sys.path.insert(0,str(ROOT/"reference"))
from prices import square_cdf

def up(x):
    return ceildiv(x.numerator,x.denominator)

@lru_cache(None)
def tariff(u,t,k,cut):
    start=u//50
    end=start+cut//50
    if end>=len(PRICE):
        return SCALE,0
    price=PRICE[end][1]
    co=inverse(t,k)
    slope=max(((v-price)*co[j-start-1] for j,(_,v) in enumerate(
        PRICE[end+1:],end+1)),default=0)
    return price,slope

@lru_cache(None)
def buckets(n,residue):
    law=square_cdf(n)
    before=0
    entries=[]
    for h in range(0,len(law)+residue+49,50):
        e=h-residue
        if e<0:
            continue
        after=law[min(e,len(law)-1)]
        if after>before:
            entries.append((e,after-before))
            before=after
    assert before==1<<(512*n)
    return entries

def moments(n,choice):
    tag,u,t,k,cut,v,w=choice
    assert u>=0 and min(t,v,w)>=0 and cut>=50 and k>0
    factor=DEN*v+k*w
    ma=mb=aa=bb=0
    for e,weight in buckets(n,u%50):
        a,slope=tariff(u+e,t,k,cut)
        b=ceildiv(slope*factor,GRID)
        ma+=weight*a
        mb+=weight*b
        aa+=weight*a*a
        bb+=weight*b*b
    mass=1<<(512*n)
    def pair(m,s):
        assert m*m<=s*mass
        return F(m,mass),F(s*mass-m*m,mass*mass)
    return (*pair(ma,aa),*pair(mb,bb))

def exterior(data,cols):
    x=memoryview(data).cast("b")
    assert len(x)==12*512*128
    out=[224 if 80<=j<272 else 0 for j in range(512)]
    for s in range(3312,5712):
        if (s-3312)//8 not in cols[s%512]:
            out[s%512]+=sum(v*v for v in x[128*s:128*s+128])
    return out

def offer(options,n):
    group=[]
    for tag,u,t,v,w in options:
        ref=50*ceildiv(u+4816*n,50)
        for a,slope,k,cut in menu(ref,t):
            b=ceildiv(slope*(DEN*v+k*w),GRID)
            group.append((a+125*b,a,b,(tag,u,t,k,cut,v,w)))
    assert group
    return min(group)[-1]

def plans(rows,traces,par,ref,harm,base,opening,cols):
    for j,col in enumerate(cols):
        i,l,h=[171*(j-d)%512 for d in range(3)]
        c,n=opening[j] if j<240 else (0,0)
        options=charges(base[j]+c,n,rows[i],rows[l],rows[h],traces[l],traces[h],
                        par[i] if par else None,harm[l] if harm else None,ref[l][2] if ref else 0)
        yield offer(options,len(col))

def control(cols,edges,stats,index):
    avg=F(0)
    miss=0
    budget=[]
    for i in range(0,512,8):
        assert all(col==cols[i] for col in cols[i:i+8])
        n=len(cols[i])
        d=F(Q,Q-99*128*n)
        m=sum(s[index] for s in stats[i:i+8])
        v=sum(s[index+1] for s in stats[i:i+8])
        avg+=m
        miss+=up_sqrt(up((d-1)*v))
        budget.append(up(d*v))
    conflicts={(i//8,j//8) for i,j in edges}
    assert all(i<j for i,j in conflicts)
    var=sum(budget)+2*sum(up_sqrt(budget[i]*budget[j]) for i,j in conflicts)
    return avg.numerator//avg.denominator-miss,up(avg)+miss,var

def bound(a,b):
    _,ma,va=a
    _,mb,vb=b
    h=LIMIT-ma
    if h<=0:
        return 10**6
    sa,sb=up_sqrt(va),up_sqrt(vb)
    k=F(200,199)
    price=k*mb/h+(va+k*sa*(F(mb,2)+sb))/(h*h)+F(199,200)**4096
    return min(10**6,up(10**6*price))

def load(rec,prior,previous):
    name=rec["case"]
    assert digest(name+".source")==rec["source"] and digest(name+".bin")==rec["witness"]
    assert digest(name+".bounds")==prior["moments_sha256"]
    assert digest(name+".trace")==previous["trace_sha256"]
    raw=Path(name+".source").read_bytes()
    cols,common,edges,tests,failed=layout(name,raw)
    base=exterior(Path(name+".bin").read_bytes(),cols)
    opening=opening_inputs(name,raw,rec)
    par=ref=harm=None
    if name in ADVANCED:
        with (ROOT/"powers/results.tsv").open() as f:
            prev=next(r for r in csv.DictReader(f,delimiter="\t") if r["case"]==name)
        assert digest(name+".par")==prev["parity_sha256"]
        assert digest(name+".mid")==prev["spectral_sha256"]
        assert digest(name+".harm")==previous["harmonic_sha256"]
        par,ref,harm=[read(name+x) for x in (".par",".mid",".harm")]
    choices=list(plans(read(name+".bounds"),read(name+".trace"),par,ref,harm,base,opening,cols))
    stats=[]
    with open(name+".offer","w") as f:
        for j,choice in enumerate(choices):
            print(j,len(cols[j]),*choice,file=f)
            stats.append(moments(len(cols[j]),choice))
    a=control(cols,edges,stats,0)
    b=control(cols,edges,stats,2)
    return (name,sum(map(len,cols))//8,tests,failed,len(common),len(edges),
            bound(a,b),*a,*b,digest(name+".free"),digest(name+".minorpairs"),digest(name+".offer"))

def table(path):
    with (ROOT/path).open() as f:
        return list(csv.DictReader(f,delimiter="\t"))

def report():
    last={r["case"]:r for r in table("harmonics/results.tsv")}
    prev={r["case"]:r for r in table("residue/results.tsv") if r["point"]=="averaged"}
    print("case\timages\tminors\tfailed\tshared\tunproved\tupper_ppm\ta_lo\ta_hi\tvar_a\tb_lo\tb_hi\tvar_b\tfree_sha256\tminors_sha256\toffers_sha256")
    for r in table("shifts/hashes.tsv"):
        name=r["case"]
        print(*load(r,prev[name],last[name]),sep="\t",flush=True)

if __name__=="__main__":
    report()
