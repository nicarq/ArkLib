from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from math import isqrt, ceil
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "freeimage"))
from rejection import (c, grid, prices, NEW, ETA, UNIT, joint, complete, placement,
                       fourth_up, denominator, tariff_fourth)
from carried_modes import moment


def half_counts():
    counts, weights = Counter(), Counter()
    for x in range(-8, 8):
        for y in range(-8, 8):
            k = x*x + 2*y*y
            counts[k] += 1
            weights[k] += 16*x*x + 96*y*y
    terms = [(k, p, weights[k]) for k, p in counts.items() if k]
    coeffs = [1]
    for j in range(1, 7169):
        num = sum(((k-j)*p+w)*coeffs[j-k] for k, p, w in terms if k <= j)
        assert num % j == 0
        coeffs.append(num//j)
    assert sum(coeffs) == 2**256
    assert sum(i*n for i, n in enumerate(coeffs)) == 112*43*2**255
    direct = [1]
    for multiplier in (1,)*16 + (2,)*48:
        tmp = [0]*(len(direct)+64*multiplier)
        for digit in range(-8, 8):
            k = multiplier*digit**2
            for i, n in enumerate(direct):
                tmp[i+k] += n
        direct = tmp
    assert coeffs == direct
    return coeffs


def half_moments():
    weights = half_counts()
    values = grid.tariff(0)[::2]

    def average(power, center=0):
        return F(sum((x-center)**power*n for x, n in zip(values, weights, strict=True)), 2**256)

    mu = ceil(average(1))
    bounds = tuple(ceil(abs(average(k, mu))) for k in range(7))
    assert bounds[:2] == (1, 1)
    row = (1, 0, 0, 0, 0, 0, 0)
    for _ in range(8):
        row = grid.t.combine(row, bounds)
    print("half grid, count coefficients, mean and row moment ceilings", len(weights), mu, *row)
    return mu, row, average(4)


def compute(halves, profile, half):
    mu, row, fourth = half if halves else (grid.moments(0)[0], grid.block((0,)), tariff_fourth(0))
    assert [j for a in range(4) for j in c.columns(29,a)] == list(range(32))
    assert all(i == 0 for i in prices["COLUMNS"][:32])
    data = [tuple(max(grid.block(p)[k] for p in part) for k in (1, 2, 6)) for part in c.parts(296)]
    data += [tuple(row[k] for k in (1, 2, 6))]*4
    sizes = [1 + isqrt(m[1]) for m in data]
    weights = [F(x, sum(sizes)) for x in sizes]
    assert sum(weights) == 1 and min(weights) > 0
    mean = c.baseline() + 32*(mu-grid.moments(0)[0])
    assert mean == (512338400688 if halves else 511903766800)
    ratio, _, h = c.parameters(mean)
    first, second, sixth = tuple(h**k*sum(m[j]/wt**(k-1) for m, wt in zip(data, weights, strict=True))
                                 for j, k in enumerate((1, 2, 6)))
    transfer = grid.START*grid.RHO
    tail = transfer*sixth/ETA**6
    inverse = fourth_up(transfer*(1+4*first+20*second+1000*sixth))
    costs = [fourth_up(transfer*tariff_fourth(i)) for i in range(5)]
    replacements = 32 if halves else 0
    cutoff = (2400-replacements)*transfer*F(c.MASS-c.square_cdf(1)[c.CAP], c.MASS)
    reserve = cutoff + F(1, 2**77) + grid.TAIL + c.OPENING + F(1, 2**39) + c.EXCEPTION + NEW
    extra = fourth_up(transfer*fourth)-costs[0]
    assert (extra > 0) == halves
    penalty = 0
    for j, i in enumerate(prices["COLUMNS"]):
        cost = costs[i]*c.BANDS[i][2] + extra*(j < 32)
        penalty += cost*complete(joint(profile, 11, *placement(j)), i < 2)/prices["capacity"](i)
    variable = penalty*inverse*ratio/mean
    total = variable+tail+reserve
    assert inverse <= F(1057 if halves else 1053,1000)
    assert tail+reserve <= F(181 if halves else 147,10**6)
    assert 5*costs[0]+extra <= (2004922673 if halves else 1934520417)
    print("halves, early multiplicity, baseline and reciprocal per billion",
          halves, profile, mean, ceil(inverse*UNIT))
    print("first 32 columns fourth norm", ceil(5*costs[0]+extra))
    print("variable, tail, reserves per trillion", *(ceil(10**12*x) for x in (variable, tail, reserve)))
    print("joint L3 upper bound per trillion and ppm", ceil(total*10**12), ceil(total*10**6))
    return ceil(total*10**6)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    assert sha256(Path("levels.txt").read_bytes()).hexdigest() == (
        ROOT / "slices/hits.log").read_text().splitlines()[-1].split()[-1]
    denominator()
    prices["setup"]()
    checks = sum(grid.verify(i) for i in range(5))
    assert checks == 11122725
    print("price inequalities", checks)
    for h in (1,3):
        values = [moment(n,h,1,F(8,n)) for n in range(1,5)]
        print("middle multiplicity and norm ceilings", h, *values)
        assert all(x <= y for x, y in zip(values,(265,453000,327000000,583000000000),strict=True))
        assert moment(1,h,1,F(8,3)) <= 220 and moment(2,h,1) <= 398000
    half = half_moments()
    assert compute(False, 3, half) == 6748
    a = compute(False, 1, half)
    b = compute(True, 1, half)
    d = compute(True, 3, half)
    assert (a, b, d) == (6058, 6149, 6845)
