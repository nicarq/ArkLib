from fractions import Fraction as F
from hashlib import sha256
from math import ceil, comb, isqrt
from pathlib import Path
import sys

from layout import ROOT
sys.path.insert(0,str(ROOT/"shortspan"))
import allowances as c

grid = c.grid
UNIT = 10**9
ETA = F(7,10)
RATE = F(23,20)
L2, L4, REM = 117, 244000, 67
BAND_PARAMS = ((5,15),(4,15),(5,20),(5,20),(4,20))


def sqrt_up(x):
    return isqrt(x-1)+1 if x else 0


def fourth_up(x):
    return F(sqrt_up(sqrt_up(ceil(x*UNIT**4))),UNIT)


def denominator():
    poly = [1,4,20,0,0,0,1000]
    prod = [0]*11
    for i,x in enumerate(poly):
        for j in range(5):
            prod[i+j] += x*(-1)**j*comb(4,j)
    assert prod[:2]==[1,0]
    assert all((-1)**i*a>=0 for i,a in enumerate(prod[2:]))
    for u in (0,1):
        coeffs = [sum(a*comb(i,j)*(7*u)**(i-j)*7**j*20**(8-i)*comb(8-j,k-j)
                      for i,a in enumerate(prod[2:]) for j in range(min(i,k)+1))
                  for k in range(9)]
        assert min(coeffs)>0
    assert (1-ETA)**4*sum(a*ETA**i for i,a in enumerate(poly))>=1
    assert (1-ETA)**4*sum(a*ETA**i for i,a in enumerate(poly[:-1]+[900]))<1
    print("reciprocal fourth power, both intervals and failed 900 control")


def set_bands(sd):
    threshold = 8*((sd*126976)**2//9)
    energy = isqrt(threshold//208)
    center = ceil(F(186*energy+37531648,126976))
    assert ceil(F(9*ceil(F(threshold,8)),126976**2))==sd**2
    bands = []
    for i,(m,k) in enumerate(BAND_PARAMS):
        u = 19264+center+224*(i in (1,2,4))+(4816 if i<2 else 14336 if i==4 else 0)
        width = c.width(327840,318615718912,sd,2*sd,157353 if i<2 else 0)
        bands.append((50*ceil(F(u,50)),width,m,k))
    assert not grid.tariff.cache_info().currsize
    grid.TYPES = c.BANDS = tuple(bands)
    c.RATE = RATE
    grid.capacity = c.capacity
    for j in range(512):
        u,_,m,_ = bands[c.band(j)]
        assert m == sum(j in c.columns(b,a) for b in range(30) for a in range(10))
        opening = 14336 if 96<=j<120 else 4816 if j<240 else 0
        assert u-50 < 19264+center+224*(80<=j<272)+opening <= u
    print("trace ceiling, energy, high center and second norm",threshold,energy,center,sd)
    print("price rows",bands)


def affine(i,sd):
    _,_,_,k = c.BANDS[i]
    n = 157353 if i<2 else 0
    v = 314705+683*416
    dv = 683
    f = 296808632440+UNIT+6*314704*683*416+683**2*3*416**2
    df = 6*314704*683+683**2*3*832
    dh = 683**2
    t = sqrt_up(sqrt_up(f+df*L2+dh*L4))
    s = sqrt_up(v+dv*L2)
    a = F(s+sd,s)
    b = F(t+2*sd,t)**3
    u = t+2*sd
    o = 1+F(3,1000*u) if n else 1
    base = UNIT*(38*832+1400)+k*(o*b*(f+2*sd*t**3)+(F(u**3,1000) if n else 0)
                                  +6*n*a*(v+sd*s)+8*n*sqrt_up(n)+3*n**2)
    error = UNIT*REM+k*(o*b*(df*L2+dh*L4)+6*n*a*dv*L2)
    return base/c.capacity(i),error/c.capacity(i)


def tariff_fourth(i):
    values = grid.tariff(i)[:grid.t.CAP+1]
    return F(sum(x**4*m for x,m in zip(values,grid.t.grid(),strict=True)),grid.t.MASS)


def allowance(sd):
    terms = [affine(i,sd) for i in range(5)]
    alpha = max(x[0] for x in terms)
    fallback = max(0,RATE-alpha)
    assert grid.START*fallback**2<=min(e**2 for _,e in terms)
    print("conditional fallback and minimum norm in billionths",
          ceil(fallback*UNIT),min(int(e*UNIT) for _,e in terms))
    m = c.baseline()
    a,b,d = c.aggregate(300)
    center,slope,h = c.parameters(m)
    assert center>=slope/12>0 and (1-ETA)/4 < F(1,12)
    first,second,sixth = a*h,b*h*h,d*h**6
    transfer = grid.START*grid.RHO
    base = transfer*alpha*(center+slope*(first+second/(1-ETA)))
    tail = transfer*sixth/ETA**6
    inverse = fourth_up(transfer*(1+4*first+20*second+1000*sixth))
    prices = [fourth_up(transfer*tariff_fourth(i)) for i in range(5)]
    agg = sum(prices[i]*c.BANDS[i][2]*terms[i][1] for i in map(c.band,range(512)))
    variable = inverse*agg*center/m
    cutoff = 2400*transfer*F(c.MASS-c.square_cdf(1)[c.CAP],c.MASS)
    other = cutoff+F(1,2**77)+grid.TAIL+c.EXCEPTION+c.OPENING+c.TAIL_MODES+F(1,2**39)
    parts = base,tail,variable,other
    total = sum(parts)
    print("baseline, uniform rate and reciprocal in billionths",m,ceil(alpha*UNIT),ceil(inverse*UNIT))
    print("variable second norms in billionths",*(ceil(x[1]*UNIT) for x in terms))
    print("base, large price, variable, other in trillionths",*(ceil(x*10**12) for x in parts))
    print("joint L3 allowance per trillion and ppm",ceil(total*10**12),ceil(total*10**6))
    assert total < F(1,100)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    sd = int(sys.argv[1])
    assert sd in (44,48,56,64)
    assert sha256(Path("levels.txt").read_bytes()).hexdigest()==(ROOT/"slices/hits.log").read_text().splitlines()[-1].split()[-1]
    denominator()
    set_bands(sd)
    print("price inequalities",sum(grid.verify(i) for i in range(5)))
    allowance(sd)
