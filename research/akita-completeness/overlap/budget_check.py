from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import ceil, isqrt
from pathlib import Path
import sys

from lanes import ROOT, low_risk, total

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "shifts"))
from risks import levels
from charges import BASE, CUTOFF, IMAGE, LOW, NOISE, Q, SCALE, columns, prices, square_cdf
from cost import GRID, MASS, UNIT, bounds_exp, ceildiv

LINEAR = (44000, 78000)
LOW_CURVE = (31, 72)
IMAGE_CURVE = (167, 336)
LOW_FEE = 42*UNIT
LOW_LIMIT = 3700
POWER = 29
BETA = 84
LIMIT = 3*UNIT
TILT = {(2, 0): 26, (2, 2): 14, (3, 0): 24, (3, 3): 12,
        (10, 0): 20, (10, 2): 12, (10, 4): 12, (10, 8): 10}
SIZES = {**dict.fromkeys((12, 13, *range(16, 23)), 10),
         **dict.fromkeys((0, 3, *range(23, 29)), 3),
         **dict.fromkeys((1, 2, 4, 5, 10, 11), 2)}
STEPS = [tuple(map(int, line.split())) for line in (HERE/"steps.txt").read_text().splitlines()]


def layout():
    cells = Counter(j for b in SIZES for j in columns(b))
    assert max(cells.values()) == 4
    assert len(SIZES) == 23 and sum(SIZES.values()) == 126
    assert all(columns(b) == [(3312+80*b+i)%512 for i in range(80)] for b in SIZES)
    widths = Counter()
    for b, n in SIZES.items():
        groups = [(414+10*b+a)%64 for a in range(10)]
        assert sum(g < 10 for g in groups)*8 == sum(j < 80 for j in columns(b))
        widths[n, min(n, sum(g < 10 for g in groups))] += 1
    assert widths.keys() == TILT.keys()
    return widths


@cache
def tilted(t, rate):
    cdf = square_cdf(1)
    assert cdf[-1] == MASS
    last = result = 0
    for x in range(IMAGE+CUTOFF+1):
        z = max(0, x-IMAGE)
        cost = z*(LINEAR[t]+IMAGE_CURVE[t]*z)
        assert cdf[x] >= last
        result += (cdf[x]-last)*bounds_exp(rate*cost, 2*UNIT, True)
        last = cdf[x]
    return result


def fee(n, w):
    return tilted_fee(n, w, TILT[n, w], POWER)


@cache
def tilted_fee(n, w, r, power):
    a, b = tilted(0, r), tilted(1, r)
    assert b >= a >= GRID*MASS
    product = a**(8*(n-w))*b**(8*w)
    target = ceildiv((GRID*product) << power, (GRID*MASS)**(8*n))
    lo, hi = 0, UNIT*20
    while hi-lo > 1:
        mid = (lo+hi)//2
        if bounds_exp(r*mid, 2*UNIT, False) >= target:
            hi = mid
        else:
            lo = mid
    assert bounds_exp(r*lo, 2*UNIT, False) < target <= bounds_exp(r*hi, 2*UNIT, False)
    return hi


def dual(t, d, slots=4, beta=BETA):
    a, b, u = LINEAR[t], LOW_CURVE[t], IMAGE_CURVE[t]
    low, image = 2*LOW_LIMIT, slots*CUTOFF
    stop = a+2*b*LOW_LIMIT
    end = a+2*u*CUTOFF
    assert stop <= end
    slopes = []
    for cap, k in [(0, F(2, b)+F(slots, u)), (low, F(slots, u)), (low+image, F(0))]:
        l = max(0, round((2*(d-cap)+a*k)/(F(1, beta)+k)))
        s, v = min(l, stop), min(l, end)
        value = l*d-F(l*l, 4*beta)-(l-s)*low-(l-v)*image
        value -= F(2*(s-a)**2, 4*b)+F(slots*(v-a)**2, 4*u)
        slopes.append((value, l, s, v))
    return max(slopes)


def floor_price(t, slots=4, beta=BETA, limit=LIMIT):
    peak = isqrt(limit//5)+9520
    if not t:
        peak = max(peak, isqrt(limit//2))
    last = BASE[t]+peak+2*LOW_LIMIT+slots*CUTOFF
    assert last <= STEPS[-1][0]
    cost = []
    for i, (e, p) in enumerate(STEPS):
        assert e == 50*i and 0 <= p < SCALE
        first = max(0, e-49)
        if first <= last:
            cost.append((ceil(p-dual(t, first-BASE[t], slots, beta)[0]), first))
    return (*max(cost), last)


def per_trillion(x):
    return ceil(10**12*x)


def rank_risk():
    rank = levels()[-1]+F(9, 2**19450)+F(1, 2**2030)+F(1, 2**4085)
    return rank+2*F(44, 2**98)+6*F(44, 2**129)+8*F(1, 2**130)


def certify():
    assert (LOW, IMAGE, CUTOFF, NOISE) == (4928, 4816, 2800, 441000000)
    assert Q == 2**32-99 and BASE == (44500, 49000) and SCALE == 512*UNIT
    widths = layout()
    image_cost = 0
    for n, w in sorted(widths):
        cost = fee(n, w)
        print("images, type-one limit, blocks, twice tilt, fee", n, w, widths[n, w], TILT[n, w], cost)
        image_cost += widths[n, w]*cost
    fixed = [floor_price(t) for t in (0, 1)]
    print("type, price, worst step, last energy")
    for t, info in enumerate(fixed):
        print(t, *info)
    base = 432*fixed[0][0]+80*fixed[1][0]
    joint = F(LIMIT, 2)+F(5*NOISE, 3)
    p = (base+LOW_FEE+image_cost+BETA*joint)/SCALE
    assert p == F(504834786467, SCALE)
    assert joint == 2235000000
    assert image_cost == 97404360867 and base == 177690425600
    print("fixed, low, image, residual", base, LOW_FEE, image_cost, BETA*joint)
    print("one rejection, ppm", ceil(p*10**6))
    low, cutoff = low_risk(LINEAR, LOW_CURVE, LOW_FEE, LOW_LIMIT)
    print("low offset, tenth norm", *total(LINEAR, LOW_CURVE))
    transfer = F(1009, 1000)
    rank = rank_risk()
    assert transfer*rank < F(1, 2**91)
    factor = F(Q, Q-99*1280)
    assert F(2**32, Q)**1280 <= factor
    one = 1-F(square_cdf(1)[IMAGE+CUTOFF], MASS)
    image = factor*(1008*one+F(23, 2**POWER))
    opening = sum(prices())
    risks = (transfer*(low+cutoff), transfer*(rank+image), opening, p**4096)
    print("low, image and rank, opening, exhaustion per trillion", *map(per_trillion, risks))
    print("joint error per trillion", per_trillion(sum(risks)))
    assert sum(risks[:3]) < F(796604, 10**12)
    assert sum(risks) < F(796604, 10**12)
    assert risks[1] < F(52839, 10**12)
    assert 4*CUTOFF*image_cost < 2133000000*(LINEAR[0]+CUTOFF*IMAGE_CURVE[0])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    certify()
