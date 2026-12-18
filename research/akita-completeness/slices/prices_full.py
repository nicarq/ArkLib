from fractions import Fraction as F
from functools import cache
from hashlib import sha256
from math import ceil, isqrt
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT/"score"),str(ROOT/"unseen")]
import tariff as t
from rates import parts, RHO, START, TAIL
from controls import minimizer, unit_derivative

MAX = 224*64
TYPES = ((24750,1220,5,16),(24950,1220,4,16),(20150,1100,5,20),
         (19900,1100,5,20),(39100,1220,4,16))
FLOOR = F(9,1000)
THETA = (t.PASS*t.B)/(t.PASS*t.B+t.A*FLOOR)
UNIT = t.UNIT


@cache
def prices():
    rows = [tuple(map(int,r.split())) for r in Path("levels.txt").read_text().splitlines()]
    assert all(i*50==e for i,(e,c) in enumerate(rows))
    assert rows[-1]==(142500,t.SCALE)
    return tuple(c for e,c in rows)


@cache
def costs(k):
    out = [0]
    for h in range(len(prices())-1):
        g = 50*h+1
        lo,hi = minimizer(k,7720,g)
        assert 0<=lo<=hi<=min(7720,g)
        assert unit_derivative(k,lo,g)<=0 and (hi==7720 or unit_derivative(k,hi,g)>=0)
        z = UNIT*lo*lo+k*(g-hi)**4
        assert z==t.charge(g,7720,k)
        out.append(z)
    return out


def capacity(i):
    _,w,_,k = TYPES[i]
    return UNIT*33000+k*w**4


@cache
def tariff(i):
    u,_,m,k = TYPES[i]
    q = capacity(i)
    assert u%50==0
    den = [1800*q+7*z for z in costs(k)]
    knots = []
    for s in range(0,m*MAX+50,50):
        start = (u+s+50)//50
        knots.append(max(-(-(price*2500*q)//d) for price,d in zip(prices()[start:],den)))
    guide = t.majorant(knots)
    values = []
    for x in range(MAX+1):
        j,r = divmod(m*x,50)
        y = guide[j] if r==0 else guide[j]+F(r,50)*(guide[j+1]-guide[j])
        values.append(ceil(y/m))
    assert len(values)==MAX+1 and all(0<=x<=y for x,y in zip(values,values[1:]))
    return tuple(values)


def verify(i):
    u,_,m,k = TYPES[i]
    rates = tariff(i)
    hull = []
    for j,y in enumerate(rates):
        while len(hull)>1:
            a,b = hull[-2:]
            if (rates[b]-rates[a])*(j-b)<(y-rates[b])*(b-a):
                break
            hull.pop()
        hull.append(j)
    slopes = [F(rates[b]-rates[a],b-a) for a,b in zip(hull,hull[1:])]
    assert min(slopes)>=0 and slopes==sorted(slopes)
    for a,b,z in zip(hull,hull[1:],slopes):
        assert all(rates[x]>=rates[a]+(x-a)*z for x in range(a,b+1))
    count=j=0
    q = capacity(i)
    penalties = costs(k)
    for s in range(0,m*MAX+1,50):
        while m*hull[j+1]<s:
            j+=1
        a = hull[j]
        floor = m*rates[a]+(s-m*a)*slopes[j]
        offset = (u+s+49+49)//50
        for h,price in enumerate(prices()[offset:]):
            assert price*2500*q*floor.denominator<=floor.numerator*(1800*q+7*penalties[h])
            count+=1
    print("band, checks, rounded mean, cutoff, endpoint",i,count,moments(i)[0],rates[t.CAP],rates[-1])
    print("price digest",sha256(" ".join(map(str,rates)).encode()).hexdigest())
    return count


@cache
def moments(i):
    values = tariff(i)[:t.CAP+1]
    mu = ceil(F(sum(x*p for x,p in zip(values,t.grid(),strict=True)),t.MASS))
    bounds = tuple(ceil(abs(F(sum((x-mu)**k*p for x,p in zip(values,t.grid(),strict=True)),t.MASS)))
                   for k in range(7))
    assert bounds[:2]==(1,1) and values[0]<=mu<=values[-1]
    return mu,bounds


def kind(column,plan):
    return 4 if plan=="blind" and column<32 else t.band(column)


def groups(plan):
    if plan!="blind":
        yield from parts(plan)
        return
    for b in range(30):
        start = 4 if b==29 else 0
        yield [tuple(kind((3312+80*b+8*a)%512,plan) for a in range(start,10))]


@cache
def row(i):
    result = (1,0,0,0,0,0,0)
    for _ in range(8):
        result=t.combine(result,moments(i)[1])
    return result


@cache
def block(group):
    result = (1,0,0,0,0,0,0)
    for i in group:
        result=t.combine(result,row(i))
    return result


@cache
def baseline(plan):
    return sum(TYPES[kind(j,plan)][2]*moments(kind(j,plan))[0] for j in range(512))


@cache
def aggregate(plan):
    choices = list(groups(plan))
    count = 296 if plan=="blind" else plan
    assert sum(len(c[0]) for c in choices)==count
    data = [tuple(max(block(g)[k] for g in c) for k in (1,2,6)) for c in choices]
    sizes = [1+isqrt(v) for _,v,_ in data]
    weights = [F(x,sum(sizes)) for x in sizes]
    assert min(weights)>0 and sum(weights)==1
    return tuple(sum(row[j]/w**(k-1) for w,row in zip(weights,data,strict=True))
                 for j,k in enumerate((1,2,6)))


def risk(plan,m,s=F(0),norm=0,alternative=False):
    count = 296 if plan=="blind" else plan
    a,b,d = aggregate(plan)
    p,c,h = t.parameters(m)
    assert c<=F(7,500) and p>=c/5
    if s:
        assert m==baseline(plan) and 0<s<1 and norm>=0
        a+=norm
        b=b/(1-s)+F(norm**2,s)
        d=d/(1-s)**5+F(norm**6,s**5)
    else:
        assert not norm
    L,S = c,5*c/4
    if alternative:
        assert p<FLOOR
        p,L,S=FLOOR,0,S+c**2/(4*(FLOOR-p))
    cutoff=8*count*F(t.MASS-t.square_cdf(1)[t.CAP],t.MASS)
    return START*RHO*(p+L*h*a+S*h*h*b+F(5,4)*h**6*d+cutoff)+F(1,2**77)+TAIL


def targets(plan,alt):
    m = baseline(plan)
    def best(l):
        return min((risk(plan,m,F(i,100),l,alt),i) for i in range(1,95))
    lo,hi=0,160
    assert best(0)[0]<F(1,100)<=best(hi*UNIT)[0]
    while hi-lo>1:
        k=(lo+hi)//2
        if best(k*UNIT)[0]<F(1,100):
            lo=k
        else:
            hi=k
    outcome,i=best(lo*UNIT)
    s=F(i,100)
    h=t.parameters(m)[2]
    assert s*F(5,4)*(h*300*UNIT/s)**6>=1
    print("moment plan, floor, sixth norm, share, ppm",plan,int(alt),lo,i,ceil(outcome*10**6))
    if plan==300 and alt:
        print("sufficient undiscounted surcharge norm in billions",int(lo/THETA))


def main():
    assert MAX==14336 and len(t.grid())==7617 and sum(t.grid())==t.MASS
    assert 39100>=24750+MAX and (3312+29*80)%512==0
    assert all((3312+29*80+i)%512==i for i in range(32))
    assert sum(TYPES[kind(j,"blind")][2] for j in range(512))==2368
    print("checked price inequalities",sum(verify(i) for i in range(5)))
    print("discount",THETA)
    for plan in (126,296,300,"blind"):
        m = baseline(plan)
        print("plan, origin and ppm",plan,m,ceil(risk(plan,m)*10**6))
        for budget in ((400,440,470,490,500) if plan!="blind" else (503,504,505,506)):
            print("budget and ppm",plan,budget,ceil(risk(plan,budget*UNIT)*10**6))
        if plan!="blind":
            for alt in (False,True):
                targets(plan,alt)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    main()
