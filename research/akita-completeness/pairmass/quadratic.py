from functools import cache
from fractions import Fraction as F
from pathlib import Path
from math import ceil
import json
from charges import K, N, R, c, ceildiv, read, verify
from prefix import options

UNIT = 10**8
GRID = 10**6
RATE = F(358,100000)
SQRT = F(598,10000)
FIRST = F(45,10000)
SECOND = F(185,10000)
BUDGET = F(22,100000)
QUOTA = F(35,1000)


def quadratic(linear,d):
    linear = abs(linear)
    if linear*100<=2*d*752:
        return ceildiv(linear**2,4*d)
    return ceildiv(75200*linear-752**2*d,10000)


@cache
def quartic(linear,cost,f):
    def derivative(k):
        return 2*cost*k*GRID**2+4*f*k**3-linear*GRID**3
    left,right = 0,GRID
    while derivative(right)<0:
        right *= 2
    while right-left>1:
        mid = (left+right)//2
        if derivative(mid)<0:
            left = mid
        else:
            right = mid
    assert derivative(left)<=0<=derivative(right)
    return ceildiv(linear*right*GRID**3-cost*left**2*GRID**2-f*left**4,GRID**4)


def intercept(m,e,b,cost,d,f,h):
    assert 1<=m<=4 and b>=0 and cost>=0 and d>0 and f>0 and h>0
    assert UNIT*N<K
    def endpoint(g):
        price = c.ceiling_at(6*(e+g)-m*R,6-m)
        return ceildiv(price*N*UNIT,K),price
    x,_ = endpoint(-10000)
    a = x+1+quadratic(-b,d)
    for g in range(-10000,180000,250):
        y,price = endpoint(g+250)
        slope = 4*(y-x)
        assert slope>=0
        q = x+1-slope*g//1000
        assert slope*g%1000==0
        a = max(a,q+quadratic(slope-b,d)+quartic(slope,cost,f)+quartic(slope,0,h))
        if price>=K+1:
            return a
        x = y
    raise ValueError("last secant missing")


@cache
def coefficients():
    out = {}
    for proj,m,e,b,cost,d,f,h in read(Path(__file__).with_name("weights.txt"),8):
        assert (proj,m,e) not in out
        a = intercept(m,e,b,cost,d,f,h)
        out[proj,m,e] = tuple(F(t,UNIT) for t in (a,b,cost,d,f,h))
    assert len(out)==240
    return out


def charges(cells,rows,projected):
    assert [j for j,u,v,w in rows]==list(range(N))
    for j,u,v,_ in rows:
        assert min(u,v)>=0
        values = []
        for m,z in options(j,u,cells):
            key = (int(j<240),m,max(42000,ceildiv(z,250)*250))
            a,b,cost,d,f,h = coefficients()[key]
            y2 = F(794 if j<240 else 635,1000)
            y4 = F(190 if j<240 else 121,100)
            linear = F(47,1000)**2*b**2
            lower = F(562,1000)
            if j<240:
                lower += F(projected[j//8]*1513,4*10**6)-F(3,10**6)
            diagonal = cost**2*(y4-lower**2)/N
            base = a+cost*y2+(d*v/10**6+f*y4+h*F(48,1000)**4)/RATE-QUOTA*(m-F(1008,N))
            total = base+(linear/FIRST+diagonal/SECOND)/(2*SQRT)
            values.append((total,cost))
        yield max(s for s,t in values),max(t for s,t in values)


def bound(name,cells,rows):
    masks = [line.split()[0] for line in Path(name+".basis").read_text().splitlines()]
    assert len(masks)==30 and all(len(m)==128 and set(m)<=set("PCR") for m in masks)
    projected = [sum(1 if i%4==0 else 4 for i,x in enumerate(m) if x=="P") for m in masks]
    fee,weights = zip(*charges(cells,rows,projected))
    baseline = sum(fee)/N+(FIRST+SECOND)/(2*SQRT)
    upper = baseline+BUDGET/(2*SECOND*SQRT)
    return upper,(1-baseline)*2*SECOND*SQRT,weights


def arithmetic():
    assert [sum((x*x-22+p)**2 for x in range(-8+p,8,2)) for p in range(2)]==[420*8,336*8]
    assert (42*448)**2<2**30 and 30*4096000<=784000000
    assert 336*832-1+F(261,10)**2*416-2>=562000
    assert SQRT**2<=RATE
    assert F(4,10000)+RATE*200/199<F(4,1000)
    assert F(635+158,1000)+2*F(1,10**6)<F(794,1000)
    assert F(121,100)+4*F(2,10**6)+6*F(635*158,10**6)+4*F(11,100000)+F(75,1000)<F(19,10)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    verify()
    arithmetic()
    print("prefix, event price upper ppm at budget, available covariance ppm floor, max weight ppm")
    for name,(cells,rows) in json.loads(Path("inputs.json").read_text()).items():
        upper,room,weights = bound(name,cells,rows)
        print(name,ceil(10**6*upper),int(10**6*room),ceil(10**6*max(weights)))
        assert upper<1
