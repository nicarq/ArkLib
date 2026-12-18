from fractions import Fraction as F
from functools import cache
from hashlib import sha256
from math import ceil, comb
from pathlib import Path
import sys

from cubic import ROOT
from combine import charge

sys.path.insert(0,str(ROOT/"reference"))
from prices import square_cdf

UNIT = 10**9
LIMIT = 509440000000
SCALE = 512*UNIT
A = F(18,25)
B = F(7,2500)
PASS = F(200,199)
CAP = 7616
V = 31700
BANDS = ((24950,1220,5,14),(25150,1220,4,14),(20350,1100,5,17),(20100,1100,5,17))
STEPS = [tuple(map(int,row.split())) for row in (ROOT/"overlap/steps.txt").read_text().splitlines()]
MASS = 1 << 512
SIZES = {**dict.fromkeys((12,13,*range(16,23)),10),
         **dict.fromkeys((0,3,*range(23,29)),3),**dict.fromkeys((1,2,4,5,10,11),2)}


def band(j):
    return int(j>=80)+int(j>=240)+int(j>=272)


def position(i):
    return band((3312+i)%512)


def majorant(raw):
    hull = []
    for i,y in enumerate(raw):
        while len(hull)>=2:
            j,k = hull[-2:]
            if (y-raw[k])*(k-j)>(raw[k]-raw[j])*(i-k):
                break
            hull.pop()
        hull.append(i)
    points = []
    for i,j in zip(hull,hull[1:]):
        slope = F(raw[j]-raw[i],j-i)
        points.extend(raw[i]+r*slope for r in range(j-i))
    points.append(F(raw[-1]))
    lift = max(y-x for x,y in zip(points,raw))
    result = [x+lift for x in points]
    assert len(result)==len(raw) and all(x>=y>=0 for x,y in zip(result,raw))
    assert all(0<=y-x<=z-y for x,y,z in zip(result,result[1:],result[2:]))
    return result


@cache
def tariff(t):
    u,w,m,k = BANDS[t]
    assert u%50==0 and STEPS[0]==(0,0) and STEPS[-1][0]==104000
    assert all(e==50*i and 0<=v<SCALE for i,(e,v) in enumerate(STEPS))
    assert all(p<=q for (_,p),(_,q) in zip(STEPS,STEPS[1:]))
    prices = [p for _,p in STEPS]+[SCALE]
    q = V*UNIT+k*w**4
    den = [1800*q]+[1800*q+7*charge(1+50*i,7520,k) for i in range(len(STEPS))]
    raw = []
    for x in range(0,m*CAP+50,50):
        start = (u+x+50)//50
        raw.append(max(-(-(p*2500*q)//d) for p,d in zip(prices[start:],den)))
    guide = majorant(raw)
    result = []
    for x in range(CAP+1):
        i,r = divmod(m*x,50)
        value = guide[i] if not r else guide[i]+F(r,50)*(guide[i+1]-guide[i])
        result.append(ceil(value/m))
    assert len(result)==CAP+1 and all(x<=y for x,y in zip(result,result[1:]))
    return tuple(result)


@cache
def grid():
    cdf = square_cdf(1)
    assert cdf[-1]==MASS
    masses = [cdf[0]]+[v-u for u,v in zip(cdf,cdf[1:CAP+1])]
    masses[-1]+=MASS-cdf[CAP]
    assert min(masses)>=0 and sum(masses)==MASS
    return masses


@cache
def moments(t):
    values = tariff(t)
    mu = ceil(F(sum(x*p for x,p in zip(values,grid())),MASS))
    terms = tuple(ceil(abs(F(sum((x-mu)**k*p for x,p in zip(values,grid())),MASS)))
                  for k in range(7))
    assert terms[:2]==(1,1) and values[0]<=mu<=values[-1]
    return mu,terms


def combine(left,right):
    return tuple(sum(comb(k,i)*left[i]*right[k-i] for i in range(k+1)) for k in range(7))


@cache
def row_moments(t):
    value = (1,0,0,0,0,0,0)
    for _ in range(8):
        value = combine(value,moments(t)[1])
    return value


def sets(n):
    if n==126:
        return SIZES
    if n==296:
        return {**dict.fromkeys(range(29),10),29:6}
    raise ValueError(n)


def options(n,b):
    from itertools import combinations
    r = sets(n)[b]
    lanes = []
    for a in range(10):
        t, = {position(80*b+8*a+i) for i in range(8)}
        lanes.append(t)
    if n==296:
        return [tuple(lanes[10-r:])]
    return sorted({tuple(sorted(x)) for x in combinations(lanes,r)})


@cache
def block(group):
    value = (1,0,0,0,0,0,0)
    for t in group:
        value = combine(value,row_moments(t))
    return value


def factors(n):
    counts = sets(n)
    assert sum(counts.values())==n
    weights = {b:max(sum(2 if t==0 else 1 for t in g) for g in options(n,b)) for b in counts}
    return {b:F(v,sum(weights.values())) for b,v in weights.items()}


def parameters(m):
    gap = LIMIT-A*m
    assert gap>0
    center = PASS*B*m/gap
    factor = PASS*B*LIMIT/(A*gap)
    assert center>=factor/12>0
    return center,factor,A/gap


def allowance(n,m,fallback=F(0)):
    center,factor,rate = parameters(m)
    linear,quadratic = factor,3*factor
    if fallback:
        assert center<fallback
        linear,quadratic = 0,3*factor+factor**2/(4*(fallback-center))
        center = fallback
    penalty = F(0)
    for b,weight in factors(n).items():
        x = rate/weight
        def loss(group):
            r = block(group)
            return linear*r[1]*x+quadratic*r[2]*x**2+12*r[6]*x**6
        penalty+=weight*max(loss(g) for g in options(n,b))
    q = 2**32-99
    rho = F(q,q-99*1280)
    assert F(2**32,q)**1280<=rho
    cutoff = 8*n*F(MASS-square_cdf(1)[CAP],MASS)
    tail = F(199,200)**4096
    risk = F(251,250)*rho*(center+penalty+cutoff)+F(1,2**77)+tail
    return center,penalty,risk


def check():
    assert F(251,250)*(1-F(32792826,10**10))*(1-F(15,10**10))>1
    assert [sum(position(i)==t for i in range(2400)) for t in range(4)]==[400,640,160,1200]
    for t in range(4):
        a = tariff(t)
        digest = sha256(" ".join(map(str,a)).encode()).hexdigest()
        print("band, width, minimum, mean ceiling, maximum, digest",t,BANDS[t][2],a[0],moments(t)[0],a[-1],digest)
    baseline = sum(moments(position(i))[0] for i in range(2400))
    print("all cells at rounded means",baseline)
    for n in (126,296):
        print("images, number of parts, possible type lists",n,len(sets(n)),sum(len(options(n,b)) for b in sets(n)))
        for m in (470,480,490,500):
            a,b,c = allowance(n,m*UNIT)
            assert c<F(1,100)
            print("budget, center, dispersion, joint upper ppm",m*UNIT,*(ceil(x*10**6) for x in (a,b,c)))
        for m in (470,480,490):
            a,b,c = allowance(n,m*UNIT,F(9,1000))
            print("with fallback, budget, center, dispersion, joint upper ppm",m*UNIT,*(ceil(x*10**6) for x in (a,b,c)))
    for m in (470,480,490,500,505):
        v = PASS*B*m*UNIT/(LIMIT-A*m*UNIT)+F(199,200)**4096
        print("all actual, budget and conditional upper ppm",m*UNIT,ceil(v*10**6))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    check()
