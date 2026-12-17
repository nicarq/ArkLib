from fractions import Fraction as F
from itertools import product,combinations
from math import comb,factorial
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"residue"))
from verify import cos_bound,transform,GRID,digits
from opening import BIAS,LIMIT,Q

def exp_range(x):
    if x<0:
        lo,hi=exp_range(-x)
        return 1/hi,1/lo
    n=20
    x/=64
    assert 0<=x<1
    s=sum(x**i/factorial(i) for i in range(n+1))
    rem=x**(n+1)/factorial(n+1)/(1-x/(n+2))
    return s**64,(s+rem)**64

def layers():
    rank=2**98
    pieces=[]
    for k in range(31,0,-1):
        if not rank:
            break
        n=max(i for i in range(k,129) if comb(i,k)<=rank)
        pieces.append((n,k,F(comb(n,k),2**98)))
        rank-=comb(n,k)
    assert rank==0 and len(pieces)==30 and min(n for n,k,p in pieces)==4
    for d in range(1,5):
        num=sum(comb(n-d,k-d) if k>=d else 0 for n,k,p in pieces)
        assert F(num,2**98)<=min(F(246,1000),F(1,4**d))
    for t,v in product(sorted({0,121}|{121-n for n,k,p in pieces if n<121}),[0,5]):
        if t==v==0:
            continue
        total=0
        for n,k,p in pieces:
            loss=max(0,t-max(121-n,0))+(v if n==126 else 0)
            exponent=F(245*t+190*v,1000)-F(k,n)*loss
            bound=exp_range(exponent)[1]
            total+=p*F(-(-(bound.numerator*10**18)//bound.denominator),10**18)
        assert total<1,(t,v,float(total))

def phases():
    fee,log_cost=[list(map(int,s.split())) for s in (HERE/"fees.txt").read_text().splitlines()]
    assert len(fee)==65 and len(log_cost)==17
    for d,v in enumerate(fee):
        lo,hi=cos_bound(2*d)
        assert 0<=lo<=hi and 0<=F(v,100000)<=1-F(hi,GRID)
        if d<=16:
            assert 0<=log_cost[d]<=80000
            assert exp_range(-F(log_cost[d],10**6))[1]<=F(lo,GRID)
    assert exp_range(-F(1,1000))[0]>=F(999,1000)

def spectra():
    for p in (0,1):
        f=[(z,2*(digits(z)[0]**2-22+p)) for z in range(p,256,2)]
        g=[(z,2*digits(z)[1]**2-43) for z in range(p,256,2)]
        assert sum(a**4 for _,a in f)<=128*16*3*420**2
        if p:
            for s,cap in [((1,3,5,7),32),((2,4,6),10)]:
                assert sum(transform(f,16*k)[0] for k in s)<cap
        else:
            from verify import even_spectrum
            even_spectrum(f)
        a=[transform(g,k)[0] for k in range(128)]
        assert 2*transform(g,1)[1]<=-F(261,10)
        assert 4*a[1]**2<=683 and 4*a[2]**2<=45 and 4*a[1]*a[3]<=81
        assert 4*a[3]*(a[2]+a[3])<=32 and sum(a[4:-3])<=27
        assert sum(a[2:-1])<=37 and sum(a[3:-2])<=30 and sum(a)<=63
        for k in (1,2):
            neg=1 if k==1 else -1
            assert transform([(z,x*neg) for z,x in g],k)[1]<-3
            for sign in (-1,1):
                assert sum(max(x*sign*c for c in cos_bound(2*k*z-128)) for z,x in g)<256*GRID
        g2=[(z,x*x) for z,x in g]
        amp=[transform(g2,k)[0]/2 for k in range(128)]
        assert amp[0]<=379 and transform(g2,1)[1]<=-213
        assert 2*amp[2]<=443 and sum(amp[3:-2])<=1810

def point():
    v=[F(i*i)-F(43,2) for i in range(-8,8)]
    assert sum(v)==0 and sum(x*x for x in v)==16*F(1513,4)
    assert sum(x**4 for x in v)<=16*3*F(1513,4)**2
    assert F(2**32,Q)**128*3+BIAS*(224*LIMIT)**4<4

def contractions():
    for links in combinations(combinations(range(4),2),2):
        assert len(set().union(*links)) in (3,4)
    edges=list(combinations(range(4),2))
    groups={}
    for graph in product(edges,repeat=4):
        degrees=[sum(i in e for e in graph) for i in range(4)]
        if any(d%2 for d in degrees):
            continue
        signature=tuple(sorted(graph))
        groups[signature]=groups.get(signature,0)+1
    counts={1:0,2:0,4:0}
    for s,m in groups.items():
        types=len(set(s))
        counts[types]+=1
        assert m=={1:1,2:6,4:24}[types]
        if types==2:
            assert all(s.count(i)==2 for i in s)
        if types==4:
            assert all(sum(i in e for e in s)==2 for i in range(4))
    assert counts=={1:6,2:15,4:3}

if __name__=="__main__":
    layers()
    phases()
    spectra()
    point()
    contractions()
    print("Checked the 30 support layers, vertices, phase and moment constants, and even edge patterns.")
