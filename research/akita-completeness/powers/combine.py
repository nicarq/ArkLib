from collections import Counter
import csv
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
from math import comb,factorial,isqrt
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(ROOT/"residue"))
from condition import CELLS,PRICE,LIMIT,SCALE,ceildiv,fixed_energy,opening_inputs,raw_line

DEN=10**9
GRID=2**112
WS=448
W2=832

def up_sqrt(x):
    return isqrt(x-1)+1 if x else 0

def low_fourth(par):
    _,active,*s=par
    assert 0<=active<=30 and len(s)==8 and min(s)>=0
    total=0
    for d in range(1,5):
        total+=42**4*WS**4*comb(4,d)*s[2*d-1]
        for k in range(d,5,2):
            p=(k-d)//2
            group=comb(k,d)*factorial(2*p)//(factorial(p)*2**p)
            total+=comb(4,k)*32**k*10**(4-k)*WS**(4-k+d)*group*W2**p*s[2*d-2]
    return 3*(420*W2)**2+ceildiv(total,10**12)

def fourth(v,n,low=0,second=0,bias=0):
    root=up_sqrt(up_sqrt(low))+2*up_sqrt(v)
    variance=(up_sqrt(second)+up_sqrt(v))**2
    if not n:
        return root**4
    return (root**4+ceildiv(4*root**3,1000)+6*variance*n+
            8*bias*n*up_sqrt(n)+4*n*n)

def charge(g,t,k):
    if not t:
        return k*g**4
    lo,hi=0,min(t,g)
    if DEN*hi<=2*k*(g-hi)**3:
        lo=hi
    while hi-lo>1:
        x=(lo+hi)//2
        if DEN*x<=2*k*(g-x)**3:
            lo=x
        else:
            hi=x
    return DEN*lo**2+k*(g-hi)**4

@lru_cache(None)
def inverse(t,k):
    return [0]+[ceildiv(GRID,charge(i*50+1,t,k)) for i in range(1,len(PRICE))]

@lru_cache(None)
def menu(u,t):
    start=u//50
    result=[]
    for k in ((1,) if t==0 else (1,4,16,64,256,1024,4096)):
        inv=inverse(t,k)
        for cut in (1250,2500,4000,6000,8500,11500,15000):
            threshold=start+cut//50
            if threshold>=len(PRICE):
                continue
            fixed=PRICE[threshold][1]
            slope=max(((PRICE[j][1]-fixed)*inv[j-start-1]
                       for j in range(threshold+1,len(PRICE))),default=0)
            result.append((fixed,slope,k,cut))
    return result

def offer(mode,u,t,v,w):
    assert 0<=t and 0<=v and 0<=w
    u=ceildiv(u,100)*100
    t=ceildiv(t,1000)*1000
    for a,b,k,cut in menu(u,t):
        penalty=ceildiv(b*(DEN*v+k*w),GRID)
        yield a,penalty,mode,u,t,k,cut,b,v,w

def options(base,noise,low,mid,high,par,ref):
    _,_,_,lx,lb,*_=low
    _,tm,qm,_,_,_,_,cross=mid
    _,th,qh,*_=high
    h=min(CELLS,ceildiv(3*th+37531648,126976))
    vh=0 if h==CELLS else ceildiv(9*qh,126976**2)
    m,vm=raw_line(tm,qm)
    v=(up_sqrt(vh)+up_sqrt(vm))**2
    w=fourth(v,noise)
    yield from offer("cap",base+h+m+CELLS,0,0,w)
    yield from offer("raw",base+h+m+9856,CELLS-9856,lx,w)
    if par:
        fl=low_fourth(par)
        yield from offer("joint",base+h+m+9856,0,0,fourth(v,noise,fl,lx,lb))
    if ref:
        _,mm,s=ref
        assert s<=9632 and s*s<=mm
        m=9632-s
        v=mm-s*s
        cov=up_sqrt(lx*v)
        if mid[5]:
            cov=min(cov,cross+s*lb)
        u=base+h+m+9856
        yield from offer("mixed",u,2*CELLS-9856-m,lx+v+2*cov,fourth(vh,noise))
        if par:
            yield from offer("middle",u,CELLS-m,v,fourth(vh,noise,fl,lx,lb))
    yield SCALE,0,"fallback",0,0,0,0,0,0,0

def select(choices):
    p=F(1)
    for _ in range(12):
        selection=[min(v,key=lambda z:z[0]*p.numerator+z[1]*p.denominator) for v in choices]
        a=sum(v[0] for v in selection)
        b=sum(v[1] for v in selection)
        if a>=LIMIT or b>=LIMIT-a:
            return a,b,F(1),selection
        rate=F(b,LIMIT-a)
        if rate==p:
            break
        assert rate<p
        p=rate
    return a,b,rate,selection

def case(values,par,ref):
    rows,base,opening=values
    choices=[]
    for j in range(512):
        i,l,h=[171*(j-d)%512 for d in range(3)]
        c,n=opening[j] if j<240 else (0,0)
        choices.append(list(options(base[j]+c,n,rows[i],rows[l],rows[h],
                                    par[i] if par else None,ref[l] if ref else None)))
    a,b,p,selection=select(choices)
    total=min(F(1),F(200,199)*p+F(199,200)**4096)
    return a,b,ceildiv(10**6*total.numerator,total.denominator),selection

def read(name):
    rows=[list(map(int,line.split())) for line in Path(name).read_text().splitlines()]
    assert [r[0] for r in rows]==list(range(512))
    return rows

def digest(path):
    return sha256(Path(path).read_bytes()).hexdigest()

def report():
    with (ROOT/"shifts/hashes.tsv").open() as f:
        cases=list(csv.DictReader(f,delimiter="\t"))
    with (ROOT/"residue/results.tsv").open() as f:
        prior={r["case"]:r for r in csv.DictReader(f,delimiter="\t") if r["point"]=="averaged"}
    print("case\tprevious_ppm\tselected_ppm\tfixed\tpenalty\tcap\traw\tjoint\tmixed\tmiddle\tparity_sha256\tspectral_sha256\tpolicy_sha256")
    for record in cases:
        name=record["case"]
        old=prior[name]
        assert digest(name+".source")==record["source"] and digest(name+".bin")==record["witness"]
        assert digest(name+".bounds")==old["moments_sha256"]
        raw=Path(name+".source").read_bytes()
        witness=Path(name+".bin").read_bytes()
        data=read(name+".bounds"),fixed_energy(witness,True),opening_inputs(name,raw,record)
        advanced=name in {"dense","scatter6","scatter56","constant","alternating","field"}
        parity=read(name+".par") if advanced else None
        spectral=read(name+".mid") if advanced else None
        a,b,p,selection=case(data,parity,spectral)
        with open(name+".policy","w") as f:
            for row in selection:
                print(*row,file=f)
        counts=Counter(s[2] for s in selection)
        assert counts["fallback"]==0 and p<int(old["selected_ppm"])
        print(name,old["selected_ppm"],p,a,b,*(counts[m] for m in ("cap","raw","joint","mixed","middle")),
              digest(name+".par") if advanced else "-",
              digest(name+".mid") if advanced else "-",digest(name+".policy"),sep="\t",flush=True)

if __name__=="__main__":
    report()
