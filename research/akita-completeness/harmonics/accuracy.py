from fractions import Fraction as F
from itertools import product
from math import comb,prod

from joint import ROOT,up_sqrt
from constants import cos_bound,GRID,digits,transform
from verify import even_spectrum

def rotation():
    r=2**98
    pieces=[]
    for k in range(31,0,-1):
        if not r:
            break
        n=max(j for j in range(k,129) if comb(j,k)<=r)
        pieces.append((n,k))
        r-=comb(n,k)
    assert not r and len(pieces)==30 and min(n for n,k in pieces)>=4
    mass={}
    miss={}
    for d in range(1,5):
        terms=[(n,F(comb(n-d,k-d)*4**d,2**98)) for n,k in pieces if k>=d]
        mass[d]=sum(p for n,p in terms)
        miss[d]=sum(p*d*((131-n)//4)/32 for n,p in terms)
        assert 0<mass[d]<=1
    for partition in ((4,),(3,1),(2,2),(2,1,1),(1,1,1,1)):
        hi=prod(mass[d] for d in partition)
        lo=hi*(1-sum(miss[d]/mass[d] for d in partition))
        assert F(68,100)<=lo<=hi<=F(94,100)

def spectral(p):
    f=[(z,2*(digits(z)[0]**2-22+p)) for z in range(p,256,2)]
    assert all(f[i][1]==f[i%8][1] for i in range(128))
    assert sum(x for z,x in f)==0 and sum(x*x for z,x in f)<=4*128*420
    if p:
        for k,cap in enumerate([0,13,3,1,1,1,3,13]):
            assert transform(f,16*k)[0]<=cap
    else:
        even_spectrum(f)
    v=[(z,2*digits(z)[1]**2-43) for z in range(p,256,2)]
    assert sum(a for z,a in v)==0
    assert all(digits(z)[1]==digits(z^1)[1] for z,a in v)
    if p:
        assert all(dict(v)[(-z)%256]==a for z,a in v)
    a=[transform(v,k)[0] for k in range(128)]
    assert 2*transform(v,1)[1]<=-F(261,10)
    assert 4*a[1]**2<=683 and 4*a[2]**2<=45 and 4*a[2]*a[3]<=21
    assert 4*a[3]**2<=10 and 4*a[4]*sum(a[2:5])<=22
    assert sum(a[5:-4])<=25 and sum(a[2:-1])<=37
    base=128*GRID
    squares=[]
    for z,x in v:
        terms=[sorted(y*c for c in cos_bound(2*(z-w))) for w,y in v]
        l,u=map(sum,zip(*terms))
        lo,hi=x*base//2-u,x*base//2-l
        assert 50*max(abs(lo),abs(hi))<=839*base
        squares.append((z,0 if lo<=0<=hi else min(lo**2,hi**2),max(lo**2,hi**2)))
    den=128*base**2*GRID
    amps=[]
    for k in range(128):
        mod=0
        for shift in (0,-128):
            spans=[sorted(x*c for x,c in product((l,u),cos_bound(2*k*z+shift)))
                   for z,l,u in squares]
            lo=sum(t[0] for t in spans)
            hi=sum(t[-1] for t in spans)
            if shift==0 and k==1:
                assert hi<0
            mod+=max(abs(lo),abs(hi))**2
        amps.append(F(up_sqrt(mod),den))
    assert amps[0]<=38 and 2*amps[2]<=23 and sum(amps[3:-2])<=466

if __name__=="__main__":
    rotation()
    for t in range(65):
        l,u=cos_bound(2*t)
        assert 0<=l<=u
        assert 10**9*(GRID-u)>=GRID*(301000*t**2-15*t**4)
        assert 4096*(GRID-u)>=GRID*t*t
    assert 3*F(261,10)**2*828/2>=844000
    assert F(839,50)**2<=282 and F(839,50)*448<=7520
    for p in (0,1):
        spectral(p)
    print("Checked both parity grids, residual transforms, cosine losses and all five support partitions.")
