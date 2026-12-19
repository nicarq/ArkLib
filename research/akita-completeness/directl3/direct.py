from bisect import bisect_left
from fractions import Fraction as F
from functools import cache
from hashlib import sha256
from math import ceil
from pathlib import Path
import json

UNIT=10**9
N=512
STOP=142500
CAP=4710
PI=F(19,5000)
RHO=F(49,50)
TRANSFER=F(200,199)
POWER=RHO**4096
PRICE_DIGEST="c1e0a437cce851c1510ad1392ef4205f3b05ada984292d7d139f06e6d127d071"


def read_prices():
    path=Path("levels.txt")
    assert sha256(path.read_bytes()).hexdigest()==PRICE_DIGEST
    points=[tuple(map(int,t.split())) for t in path.read_text().splitlines()]
    assert all(e==i*50 for i,(e,c) in enumerate(points))
    price=[c for e,c in points]
    assert price[0]==0 and price[-1]==N*UNIT and price==sorted(price)
    return price


def parameters(opening):
    k=5 if opening else 6
    w=1419 if opening else 1299
    return k,UNIT*12714+k*w**4


def penalty(k,g):
    a,b=0,min(g,CAP)
    def deriv(z):
        return UNIT*z-2*k*(g-z)**3
    if deriv(b)<=0:
        a=b
    else:
        while b-a>1:
            t=(a+b)//2
            if deriv(t)<=0:
                a=t
            else:
                b=t
    assert deriv(a)<=0 and (a==b or deriv(b)>=0)
    return UNIT*a*a+k*(g-b)**4


@cache
def abscissae(k):
    points=tuple(penalty(k,g) for g in range(0,STOP-36000,50))
    assert points[0]==0 and all(a<b for a,b in zip(points,points[1:]))
    return points


def support_line(cost,price,mass):
    hull=[]
    for x,y in zip(cost,price):
        while len(hull)>=2:
            a,b=hull[-2]
            c,d=hull[-1]
            if (y-d)*(c-a)<(d-b)*(x-c):
                break
            hull.pop()
        hull.append((x,y))
    i=bisect_left(hull,(ceil(mass/PI),))
    assert 0<i<len(hull)
    a,b=hull[i-1]
    c,d=hull[i]
    slope=F(d-b,c-a)
    return ceil(b-slope*a),ceil(slope*mass/PI)


def tariff():
    levels=read_prices()
    lines={}
    checks=0
    for opening in (0,1):
        k,mass=parameters(opening)
        grid=abscissae(k)
        for e in range(36000,54001,50):
            prices=levels[e//50+1:]
            a,b=support_line(grid,prices,mass)
            assert min(a,b)>=0 and a*100<=71*(a+b)
            for cost,fee in zip(grid,prices):
                assert (fee-a)*5000*mass<=b*19*cost
                checks+=1
            x=F(e-45000,1000)
            assert a+b<=10**6*(894+78*opening+162*x+17*x*x)
            assert a<=10**6*(650+100*x+F(27,2)*x*x)
            lines[e,opening]=(a,b)
    print("affine prices",len(lines),"intervals",checks)
    return lines


def ceiling(e):
    return max(36000,min(54000,50*((e+49)//50)))


def summary(row):
    return str(sha256(Path(row).read_bytes()).hexdigest())


def certificates(name,cells,rows):
    def records(ext):
        values=[tuple(map(int,line.split())) for line in Path(name+ext).read_text().splitlines()]
        assert [v[0] for v in values]==list(range(512))
        return values
    second=records(".second")
    parity=records(".min")
    assert len(cells)==2400 and 0<=min(cells)<=max(cells)<=14336
    assert [row[0] for row in rows]==list(range(512))
    for j,u,v,w in rows:
        low=171*j%512
        middle=171*(j-1)%512
        assert min(parity[low][1:])>=500
        _,p,t,minimum=second[middle]
        assert minimum>=0 and 0<=p<=UNIT//1000 and 0<=t<=16*UNIT
        assert v<=31617 and w+180+19<=(1419 if j<240 else 1299)
        center=u-224+sum(cells[(j-3312)%512::512])
        assert center<=54000
        yield j,ceiling(center),w+180+19


def profiles(name,cells,rows,lines):
    baseline=cost=mass=spread=0
    upper=0
    for j,e,_ in certificates(name,cells,rows):
        upper=max(upper,e)
        mass+=e
        spread+=(e-45000)**2
        a,b=lines[e,int(j<240)]
        baseline+=a
        cost+=b
    assert mass<=N*44850 and spread<=N*2000**2
    assert (baseline+cost)*50<N*UNIT*49 and baseline*10<N*UNIT*7
    raw=PI*cost/(RHO*N*UNIT-baseline)
    assert 0<raw<PI
    ppm=ceil((TRANSFER*raw+POWER)*10**6)
    print(name,ceil(F(mass,N)),ceil(F(spread,N)),upper,ceil(F(baseline,512000)),
          ceil(F(baseline+cost,512000)),ppm)
    print(name,"second harmonic digest",summary(name+".second"))


def budget():
    assert F(894,1000)+F(78*240,512000)-F(162*15,100000)+F(17*4,1000)<RHO
    assert F(650,1000)-F(100*15,100000)+F(27*4,2000)<F(7,10)
    assert POWER<F(1,2**119)
    assert TRANSFER*PI+POWER<F(382,100000)
    first=PI+PI*F(12,1000)/(RHO-F(7,10))+(1-PI)*F(4,10**6)/(RHO-F(7,10))
    assert TRANSFER*first+POWER<F(4,1000)
    print("unconditional ceilings in parts per billion if the respective hypotheses hold",
          *(ceil((TRANSFER*t+POWER)*10**9) for t in (PI,first)))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    prices=tariff()
    budget()
    print("prefix mean mean_square_deviation max_center intercept_ppm score_ppm exhaustion_ppm")
    data=json.loads(Path("inputs.json").read_text())
    assert list(data)==["separate","two","repeat","constant","alternating","field"]
    for label,(cells,rows) in data.items():
        profiles(label,cells,rows,prices)
