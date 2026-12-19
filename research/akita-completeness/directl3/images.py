from math import isqrt
import sys

from direct import (UNIT, N, RHO, CAP, TRANSFER, Path, F, cache, ceil, json,
                    certificates, penalty, read_prices)

ROOT=Path(__file__).resolve().parents[1]
sys.path[:0]=[str(ROOT/"score"),str(ROOT/"unseen")]
import tariff as t
from rates import parts, RHO as DENSITY, START
from controls import minimizer

LEVELS=read_prices()
MAX=14336
BANDS=((24710,1413,5,5),(24940,1413,4,5),(20120,1295,5,6),(19890,1295,5,6))
ALPHA=F(3,5)
BETA=F(37,25000)


@cache
def gaps(k):
    costs=[0]
    for g in range(1,142501):
        a,b=minimizer(k,CAP,g)
        assert 0<=a<=b<=min(CAP,g)
        value=UNIT*a*a+k*(g-b)**4
        assert value==penalty(k,g)
        costs.append(value)
    return costs


@cache
def rates(i):
    u,w,m,k=BANDS[i]
    mass=UNIT*12714+k*w**4
    b=BETA.numerator
    d=BETA.denominator
    a=int(ALPHA*d)
    assert ALPHA*d==a
    den=[a*mass+b*c for c in gaps(k)]
    num=[p*d*mass for p in LEVELS]
    knots=[]
    for x in range(MAX+1):
        center=u+m*(x+1)
        start=(center+49)//50
        gap=50*start+1-center
        maximum=-(-num[start]//den[0])
        for y,z in zip(num[start+1:],den[gap::50]):
            if y>maximum*z:
                maximum=-(-y//z)
        knots.append(maximum)
    guide=t.majorant(knots)
    values=tuple(ceil(y/m) for y in guide)
    assert all(p*m>=x for x,p in zip(knots,values,strict=True))
    assert all(0<=x<=y for x,y in zip(values,values[1:]))
    return values


@cache
def moments(i):
    values=rates(i)[:t.CAP+1]
    mu=ceil(F(sum(x*n for x,n in zip(values,t.grid(),strict=True)),t.MASS))
    def central(k):
        return F(sum((x-mu)**k*n for x,n in zip(values,t.grid(),strict=True)),t.MASS)
    cost=tuple(ceil(abs(central(k))) for k in range(7))
    assert cost[0]==1 and cost[1]<=1 and values[0]<=mu<=values[-1]
    return mu,cost


@cache
def group(indices):
    out=1,0,0,0,0,0,0
    for i in indices:
        for _ in range(8):
            out=t.combine(out,moments(i)[1])
    return out


@cache
def aggregate(plan):
    choices=list(parts(plan))
    assert sum(len(c[0]) for c in choices)==plan
    data=[tuple(max(group(g)[k] for g in c) for k in (1,2,6)) for c in choices]
    sizes=[1+isqrt(v) for _,v,_ in data]
    weights=[F(x,sum(sizes)) for x in sizes]
    assert min(weights)>0 and sum(weights)==1
    return tuple(sum(row[j]/w**(k-1) for w,row in zip(weights,data,strict=True))
                 for j,k in enumerate((1,2,6)))


def reserve(plan,m,threshold,share=F(0),norm=0,floor=F(0)):
    k=threshold*N*UNIT
    gap=k-ALPHA*m
    assert gap>0
    p=TRANSFER*BETA*m/gap
    c=TRANSFER*BETA*k/(ALPHA*gap)
    h=ALPHA/gap
    assert c<=F(7,500) and p>=c/5
    a,b,d=aggregate(plan)
    if share>0:
        assert 0<share<1 and norm>=0
        assert share*F(5,4)*(h*400*UNIT/share)**6>=1
        a+=norm
        b=b/(1-share)+norm**2/share
        d=d/(1-share)**5+norm**6/share**5
    else:
        assert norm==0
    cutoff=8*plan*F(t.MASS-t.square_cdf(1)[t.CAP],t.MASS)
    linear,quadratic=c,F(5,4)*c
    if floor:
        assert p<floor
        linear=0
        quadratic+=c*c/(4*(floor-p))
        p=floor
    return START*DENSITY*(p+linear*h*a+quadratic*h*h*b+F(5,4)*h**6*d+cutoff)+F(1,2**77)+threshold**4096


def inventory():
    return sum(moments(t.position(i))[0] for i in range(2400))


def target(plan,tau,m,floor=F(0)):
    def best(x):
        return min((reserve(plan,m,tau,F(s,100),x*10**8,floor),s) for s in range(1,96))
    low,high=0,501
    if best(0)[0]>=F(4,1000):
        print("no margin",plan,tau,floor)
        return
    assert best(low)[0]<F(4,1000)<=best(high)[0]
    while high-low>1:
        mid=(low+high)//2
        if best(mid)[0]<F(4,1000):
            low=mid
        else:
            high=mid
    risk,share=best(low)
    print("norm in 100 millions, weight percent, ppb",plan,tau,floor,low,share,ceil(risk*10**9))


def fixture(name,cells,rows):
    assert len(list(certificates(name,cells,rows)))==N
    for j,u,v,w in rows:
        base,width,_,_=BANDS[t.band(j)]
        assert u-224<=base and w+199<=width and v<=31617
    full=0
    delta=[]
    for l,x in enumerate(cells):
        i=t.position(l)
        price=rates(i)[x]
        full+=price
        delta.append(moments(i)[0]-price)
    worst=full
    for b,n in t.sets(126).items():
        runs=[sum(delta[r:r+8]) for r in range(80*b,80*b+80,8)]
        worst+=sum(sorted(runs,reverse=True)[:n])
    partial=full+sum(delta[:2320])+sum(delta[2352:])
    print(name,"all actual, 126 worst placement, 296",full,worst,partial)


def results():
    base=inventory()
    print("mean prices",*(moments(i)[0] for i in range(4)),"total",base)
    for plan in (126,296,300):
        for m in (base,510*UNIT,512*UNIT,514*UNIT,516*UNIT,520*UNIT):
            print(plan,m,*(ceil(reserve(plan,m,q)*10**6) for q in (RHO,F(199,200))))
        for q in (RHO,F(199,200)):
            target(plan,q,base)
        target(plan,F(199,200),base,F(382,100000))
    for name,(cells,rows) in json.loads(Path("inputs.json").read_text()).items():
        fixture(name,cells,rows)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    results()
