from fractions import Fraction as F
from hashlib import sha256
from math import ceil
from pathlib import Path
import sys
from cell_moments import ROOT, CELL
from periodic import BALL, NONCONSTANT, PERIODIC, TRANSFER
from integrate import c, grid, ETA, UNIT, L2, L4, REM, sqrt_up, fourth_up, tariff_fourth, denominator

FULL = "full"
FRONT = "front"
PLANS = {FULL:(1070,64,F(5,4),(4,4,4,4,4)), FRONT:(785,90,F(6,5),(15,15,20,20,20))}
V0 = 314705+683*416
F0 = 296808632440+UNIT+6*314704*683*416+683**2*3*416**2
BANDS = tuple(c.band(j) for j in range(512))


def setup(plan):
    center,width,rate,weights = PLANS[plan]
    row_cap = 25*CELL if plan==FULL else 135000+2*CELL
    assert 186*(row_cap+28*6000)+37531648<=126976*center
    bands = []
    for i,(m,k) in enumerate(zip((5,4,5,5,4),weights,strict=True)):
        u = 19264+center+224*(i in (1,2,4))+(4816 if i<2 else CELL if i==4 else 0)
        w = c.width(327840,318615718912,width,2*width,157353 if i<2 else 0)
        bands.append((50*ceil(F(u,50)),w,m,k))
    assert not grid.tariff.cache_info().currsize
    grid.TYPES = c.BANDS = tuple(bands)
    c.RATE = rate
    grid.capacity = c.capacity
    for j,i in enumerate(BANDS):
        u,_,m,_ = bands[i]
        assert m==sum(j in c.columns(b,a) for b in range(30) for a in range(10))
        opening = CELL if 96<=j<120 else 4816 if j<240 else 0
        assert u-50 < 19264+center+224*(80<=j<272)+opening <= u
    print("plan, high center, capacity rate",plan,center,rate)
    print("price rows",bands)


def coefficients(i,s,t,limits):
    second,fourth,remaining = limits
    v1 = 683*second
    f1 = (6*314704*683+683**2*3*832)*second+683**2*fourth
    _,_,_,k = c.BANDS[i]
    n = 157353 if i<2 else 0
    a = F(825+s,825)
    b = F(1103+2*t,1103)**3
    if n:
        b *= F(1000003,1000000)
    cubic = 8*n*397
    base = UNIT*33016+k*(b*F0+(10**6 if n else 0)+6*n*a*V0+cubic+3*n*n)
    extra = UNIT*remaining+k*(b*f1+6*n*a*v1)
    scale = c.capacity(i)
    return (base/scale,extra/scale,F(k*cubic,scale),6*k*n*a*825/(s*scale),k*b*F(1103,t)**3*2/scale)


def charge(plan):
    m = c.baseline()
    a,b,d = c.aggregate(300)
    center,slope,h = c.parameters(m)
    assert center>=slope/12>0
    first,second,sixth = a*h,b*h*h,d*h**6
    transfer = grid.START*grid.RHO
    base = transfer*(center+slope*(first+second/(1-ETA)))
    large = transfer*sixth/ETA**6
    inverse = fourth_up(transfer*(1+4*first+20*second+1000*sixth))
    prices = [fourth_up(transfer*tariff_fourth(i))*c.BANDS[i][2] for i in range(5)]
    cutoff = 2400*transfer*F(c.MASS-c.square_cdf(1)[c.CAP],c.MASS)
    other = cutoff+F(1,2**77)+grid.TAIL+c.EXCEPTION+c.OPENING+c.TAIL_MODES+F(1,2**39)
    print("mean, reciprocal per billion",m,ceil(inverse*UNIT))
    print("column fourth norms",*(ceil(x) for x in prices))
    narrow = (L2,L4,REM)
    options = [(narrow,0,560,560),(NONCONSTANT,0,540,510),(PERIODIC,0,500,420)]
    if plan==FRONT:
        options = [(narrow,r,r+92,r+78) for r in (20,24,30,35,38,40)]
    for limits,r,s,t in options:
        if plan==FULL:
            raw = 528 if limits==PERIODIC else 525
            excess,s2,s4 = 31,raw+31,raw+16
        else:
            excess,s2,s4 = r+8,r+72,r+68
        rows = [coefficients(i,s,t,limits) for i in range(5)]
        alpha = max(x[0] for x in rows)
        def combine(k):
            v = [prices[i]*rows[i][k] for i in BANDS]
            if plan==FULL or k==1:
                return sum(v)
            z = 512*sum(x*x for x in v)
            return F(sqrt_up(ceil(z*UNIT**2)),UNIT)
        extra = combine(1)+excess*combine(2)+s2**2*combine(3)+s4**4*combine(4)
        loss = TRANSFER/BALL if limits==NONCONSTANT else 0
        terms = alpha*base,large,extra*inverse*center/m,other+loss
        print("harmonic ceilings",*limits)
        ppm = ceil(10**6*sum(terms))
        print("front threshold, second, half fourth, Young parameters",r,s2,s4,s,t)
        print("base, large, variable, other per trillion",*(ceil(10**12*x) for x in terms))
        print("joint L3 allowance per trillion and ppm",ceil(10**12*sum(terms)),ppm)
        if plan==FULL:
            assert ppm<={narrow:38279,NONCONSTANT:41659,PERIODIC:58427}[limits]
        elif r==40:
            assert ppm>10000
        else:
            assert ppm<10000


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    digest = sha256(Path("levels.txt").read_bytes()).hexdigest()
    assert digest==(ROOT/"slices/hits.log").read_text().splitlines()[-1].split()[-1]
    denominator()
    setup(sys.argv[1])
    print("price inequalities",sum(grid.verify(i) for i in range(5)))
    charge(sys.argv[1])
