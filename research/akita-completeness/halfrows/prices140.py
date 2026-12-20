"""Integer comparison for 132 full images and eight additional images priced by halves."""
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import ceil, isqrt
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "directl3"))
import images as prior

t = prior.t
BLOCKS = (0, 1, 2, 3, 4, 5, 10, 11)
MASS = 16**64
UNIT = prior.UNIT
ORDERS = (1, 2, 6)
ETA = F(646,10**6)
TARGET = (F(1,100)-ETA)/(1-ETA)


@cache
def half_grid():
    counts = [1]
    for weight in [2]*16 + [4]*48:
        next_counts = [0]*(len(counts)+64*weight)
        for i, n in enumerate(counts):
            for d in range(-8, 8):
                next_counts[i+weight*d*d] += n
        counts = next_counts
    assert len(counts) == 14337 and sum(counts) == MASS
    assert sum(i*n for i,n in enumerate(counts)) == 4816*MASS
    assert sum((i-4816)**2*n for i,n in enumerate(counts)) == 832*1513*MASS//4
    return counts


@cache
def half_terms(band, cap):
    counts = half_grid()
    rates = prior.rates(band)
    price = rates[:cap+1]
    weights = counts[:cap] + [sum(counts[cap:])]
    assert sum(weights) == MASS
    mu = ceil(F(sum(x*n for x,n in zip(price,weights,strict=True)),MASS))
    def bound(k):
        return ceil(abs(F(sum((x-mu)**k*n for x,n in zip(price,weights,strict=True)),MASS)))
    moments = tuple(bound(k) for k in range(7))
    assert moments[0] == 1 and moments[1] <= 1
    image = (1,0,0,0,0,0,0)
    for _ in range(8):
        image = t.combine(image,moments)
    return mu, image


@cache
def aggregation(cap):
    rows = []
    assert sum(t.SIZES.values()) == 126 and sum(10-t.SIZES[b] for b in BLOCKS) == 62
    for b in t.sets(126):
        if b in range(23,29):
            lanes = []
            for a in range(10):
                band, = {t.position(80*b+8*a+d) for d in range(8)}
                lanes.append(band)
            options = {tuple(sorted(x)) for x in combinations(lanes,4)}
        else:
            options = t.options(126,b)
        rows.append(tuple(max(prior.group(g)[k] for g in options) for k in ORDERS))
    assert sum(4 if b in range(23,29) else n for b,n in t.SIZES.items()) == 132
    assert len(rows) == 23
    premium = 0
    for b in BLOCKS:
        bands = set()
        for a in range(10):
            band, = {t.position(80*b + 8*a + d) for d in range(8)}
            bands.add(band)
        premium += 8*max(half_terms(i,cap)[0]+1-prior.moments(i)[0] for i in bands)
        rows.append(tuple(max(half_terms(i,cap)[1][k] for i in bands) for k in ORDERS))
    sizes = [isqrt(row[1])+1 for row in rows]
    weights = [F(s,sum(sizes)) for s in sizes]
    assert sum(weights) == 1 and len(weights) == 31 and min(weights) > 0
    costs = tuple(sum(row[j]/w**(k-1) for w,row in zip(weights,rows,strict=True))
                  for j,k in enumerate(ORDERS))
    return prior.inventory()+premium, costs


def exhaustion(cap, budget, threshold, sixth=F(5,4)):
    k = threshold*512*UNIT
    gap = k-prior.ALPHA*budget
    assert gap > 0
    charge = prior.TRANSFER*prior.BETA*budget/gap
    c = prior.TRANSFER*prior.BETA*k/(prior.ALPHA*gap)
    h = prior.ALPHA/gap
    assert 0 < c <= F(7,500) and charge >= c/5
    a,b,d = aggregation(cap)[1]
    assert sixth >= F(5,4)
    full_tail = 8*132*F(t.MASS-t.square_cdf(1)[t.CAP],t.MASS)
    split_tail = 2*8*8*F(sum(half_grid()[cap+1:]),MASS)
    estimate = charge + c*h*a + F(5,4)*c*h*h*b + sixth*h**6*d
    return (prior.START*prior.DENSITY*(estimate+full_tail+split_tail)
            + F(1,2**76) + threshold**4096)


def transfer(cap,budget,r):
    threshold = F(199,200)
    gap = threshold*512*UNIT-prior.ALPHA*budget
    assert 0 < r < 1
    rate = 512*UNIT/((1-r)*gap)
    sixth = F(5,4)+F(507,500)*F(3125,46656)/((1-r)*r**5)
    return exhaustion(cap,budget,threshold,sixth),rate


def chord():
    a = F(399,640)
    assert 512*a == 80*F(120,100)+160*F(56,100)+32*F(50,100)+240*F(49,100)
    factor = prior.START*prior.TRANSFER
    debit = F(1492,10**6)
    room = (TARGET-a**4096)*(1-a)-factor*debit
    assert room*10**9//1 == 2019147 and room/factor*10**9//1 == 2001047
    assert a**4096+factor*debit/(1-a) < F(4,1000)
    print("chord raw room ppb on reached and initial laws",room*10**9//1,room/factor*10**9//1)
    print("initial combined budget ppb",(debit+room/factor)*10**9//1)


def controls():
    extra = 88*F(1,2**98)+264*F(1,2**129)+8*F(1,2**130)+F(1,2**1899)
    assert F(1,2**77)+prior.START*prior.TRANSFER*extra < F(1,2**76)
    assert all(sum(1 if j%4==0 else 2 for j in range(i,i+64))==112 for i in (0,64))
    assert prior.DENSITY == F(2**32-99,2**32-99-99*1280)
    assert t.CAP==7616 and len(t.grid())==7617
    assert aggregation(9000)[0]==509938793968
    assert exhaustion(9000,520*UNIT,F(199,200)) <= F(3946938,10**9)
    assert exhaustion(9000,512*UNIT,F(49,50)) <= F(3944159,10**9)
    cdf = t.square_cdf(1)
    def encode(coefficients):
        return int.from_bytes(b"".join(c.to_bytes(65,"little") for c in coefficients),"little")
    assert not any(half_grid()[1::2])
    assert encode(half_grid()[::2])**2 == encode([cdf[0]]+[y-x for x,y in zip(cdf,cdf[1:])])
    bound,rate = transfer(9000,520*UNIT,F(13,100))
    assert bound <= F(4123632,10**9) and rate <= F(2980682,10**6)
    assert F(4123632,10**9)+F(2980682,10**6)*F(1756,10**6) < TARGET


def report():
    controls()
    chord()
    assert prior.inventory() == 509242680720
    assert ceil(10**6*prior.reserve(126,520*UNIT,F(199,200))) == 3942
    print("cap, baseline, two-half cutoff ppb, L3 ppb at 520U, selection ppb at 512U")
    for cap in (7616,8000,8300,8500,8700,9000,9400,10000,14336):
        baseline = aggregation(cap)[0]
        risk = exhaustion(cap,520*UNIT,F(199,200))
        follow = exhaustion(cap,512*UNIT,F(49,50))
        print(cap, baseline, ceil(10**9*128*F(sum(half_grid()[cap+1:]),MASS)),
              ceil(risk*10**9),ceil(follow*10**9))

    cap = 9000
    larger = exhaustion(cap,522*UNIT,F(199,200))
    assert larger < F(4,1000)
    print("L3 ppb at 522U",ceil(larger*10**9))
    print("r percent, fixed term ppb, raw multiplier millionths, raw room ppb at zero residual")
    for h in (8,10,12,13,14,15,16,17,18,20,25,30,35,40,50,60,70,80):
        bound,rate = transfer(cap,520*UNIT,F(h,100))
        room = (TARGET-bound)/rate
        print(h,ceil(bound*10**9),ceil(rate*10**6),room*10**9//1)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    report()
