from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
import json
import sys

from regenerate import all_records, score
from energy import D, analyze, budget, density, expint, plane_excess, rates, raw, tail_table

LIMIT = 1 << (96 - 42)
R_FINE = F(19, 1000)
R_COARSE = F(54, 1000)

def fixed_part(j, column):
    n = sum(x[0] for x in column)
    assert 0 <= n <= 4
    fixed = F(sum(sum(x[1:]) for x in column), 4) - 56*n
    if 80 <= j < 144 or 208 <= j < 240:
        fixed += 224
    assert fixed.denominator == 1 and fixed >= 0
    return n, int(fixed)

def staircase(j, column, tails):
    return levels(*fixed_part(j, column), tails)

def levels(n, fixed, tails):
    prior = D
    steps = []
    for cut, rate in sorted(rates.items()):
        assert 0 <= rate <= F(43, 100)
        steps.append((rate, prior))
        if cut >= fixed:
            prior = tails[n][min(cut-int(fixed), 14336*n)] if n else 0
            if prior <= LIMIT:
                return steps
    raise ValueError("no clipping level certified")

def upper_moment(steps, transform):
    previous = value = 0
    for rate, tail in steps:
        y = transform(rate)
        assert y >= previous
        value += (y - previous) * tail
        previous = y
    return F(value, D)

@lru_cache(None)
def grid_exp(t, x):
    return expint(t*x, True)

def price_product(all_steps, t):
    product = 1
    for steps in all_steps:
        cap = upper_moment(steps, lambda x: grid_exp(t, x))
        product *= -(-cap.numerator // cap.denominator)
    return product

def cut_passes(product, t, r):
    v = (t*512*r - 20)/64
    if v < 0:
        return False
    assert v <= 40
    return product <= D**(512-64)*expint(v, False)**64

def minimum_milli(product, t):
    lo, hi = 0, 100
    assert cut_passes(product, t, F(hi, 1000))
    while hi-lo > 1:
        mid = (hi+lo)//2
        if cut_passes(product, t, F(mid, 1000)):
            hi = mid
        else:
            lo = mid
    assert not cut_passes(product, t, F(lo, 1000))
    return hi

def compare(i, record, tails):
    src = score(i, record)
    previous = analyze(src, tails)
    assert all(record[k] == v for k, v in previous.items())
    cols = src["columns"]
    assert len(cols) == 512 and record["holes"] == 16
    steps = [staircase(j, col, tails) for j, col in enumerate(cols)]
    mean = sum(upper_moment(s, lambda x: x) for s in steps)
    second = sum(upper_moment(s, lambda x: x*x) for s in steps)
    peak = max(s[-1][0] for s in steps)
    assert mean <= F(17,2) and second <= F(2,5) and peak <= F(43,100)
    assert 512*R_COARSE - F(17,2) >= 19
    assert 19**2 >= 20*(4*F(2,5) + 2*F(43,100)*19)
    original = price_product(steps, 3)
    sharper = price_product(steps, 40)
    assert cut_passes(sharper, 40, R_FINE)
    h,v = raw(src)
    coeff = F(12,11*1024)
    distance = int(24900000-49152-470000-20680794-1267730-coeff*h)
    assert distance > 0
    assert coeff**2*F(1001,981)*v + 161513356 <= F(100,10**6)*distance**2
    refreshed = budget(h, v, R_FINE, 16, t=F(17,10), margin=470000)
    return dict(index=i, distance=distance, score_sha256=record["score.json"], mean=str(mean),
                second=str(second), peak=str(peak), prior_milli=record["reject_milli"],
                tilt3_milli=minimum_milli(original, 3), tilt40_milli=minimum_milli(sharper, 40),
                coarse_milli=54, fine_milli=19, old_success_ppm=previous["success_ppm"],
                **refreshed)

def verify(tails):
    assert density <= F(1001,1000)
    assert plane_excess(F(17,10),470000,11,16) <= F(292,10**8)
    assert budget(8*10**8,75*10**12,R_FINE,16,t=F(17,10),margin=470000)["gap"] >= 1580000
    items = [compare(i,r,tails) for i,r in enumerate(all_records())]
    assert [x["index"] for x in items] == list(range(6))
    return items

if __name__ == "__main__":
    for result in verify(tail_table(Path(sys.argv[1]))):
        print(json.dumps(result, sort_keys=True))
