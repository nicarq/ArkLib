import sys
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import pairwise
from math import ceil, comb
from pathlib import Path

R = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(R / name) for name in ("jointcost", "highcost")]
from normals import failure
from pair import (
    BETA,
    CAP,
    GRIDP,
    HI,
    LO,
    PROB,
    M,
    N,
    P,
    Q,
    S,
    ceiling,
    joint,
    root,
    rows,
    tops,
    up,
)

from high import G, columns, schedule, square_cdf

sys.path.insert(0, str(R / "collective"))
from mixture import BLOCKS, COEFFICIENTS, DEN, half_grid, quartic

if not __debug__:
    raise RuntimeError("Use assertions.")
DENS = F(201, 200)
TRANS = F(200, 199)
ALPHA = F(3, 5)
GUARD = F(4, 5)
BASE = 509958579976
ORDER = 24
MASS = 2**512
CDF = square_cdf(1)
COUNTS = [CDF[0]] + [b - a for a, b in pairwise(CDF)]
MINP = GRIDP[-1]
assert DENS >= F(1003291, 1000000) * F(2**32, Q) ** 1280
assert S - G == BASE * ALPHA


@cache
def stats(i):
    rates = P[i]
    assert len(rates) == len(CDF) and all(a <= b for a, b in pairwise(rates))
    mu = ceil(F(sum(p * c for p, c in zip(rates, COUNTS, strict=True)), MASS))
    z = [(x - mu, c) for x, c in zip(rates, COUNTS, strict=True) if c]
    mo = tuple(
        ceil(abs(F(sum(w * x**n for x, w in z), MASS))) for n in range(ORDER + 1)
    )
    assert mo[0] == 1 and mo[1] <= 1
    return mu, mo


def blocks():
    actual = [columns[(i + 3312) % 512] for i in range(2400)]
    assert Counter(actual) == {i: M[i] * N[i] for i in range(4)}
    for i in range(29):
        yield tuple(sorted(actual[80 * i : 80 * (i + 1)]))
    for j in range(10):
        s = 2320 + 8 * j
        yield tuple(actual[s : s + 8])


@cache
def upper(i, halves):
    a = COEFFICIENTS[i]
    assert a[4] > 0 and 8 * a[2] * a[4] > 3 * a[3] ** 2
    grid = half_grid() if halves else COUNTS
    center = stats(i)[0]
    rates = P[i]
    assert (
        F(sum(x * y for x, y in zip(rates, grid, strict=True)), sum(grid)) > center - 1
    )
    paid = []
    for e, count in enumerate(grid):
        num = quartic(i, e)
        assert num >= rates[e] * DEN
        if count:
            paid.append((ceil(F(num, DEN)) + 1 - center, count))
    mass = sum(grid)
    return tuple(
        ceil(abs(F(sum(w * x**k for x, w in paid), mass))) for k in range(ORDER + 1)
    )


def total_cost(response=False):
    groups = Counter(
        (group, response and b in BLOCKS) for b, group in enumerate(blocks())
    )
    assert tuple(BLOCKS) == (0, 1, 2, 3, 4, 5, 10, 11)
    total = sum(
        count * sum(stats(i)[0] for i in group)
        for (group, halves), count in groups.items()
    )
    print("whole, previous", total, BASE, flush=True)
    assert total <= BASE
    out = {s: F(0) for s in range(2, ORDER + 1, 2)}
    for (group, halves), count in groups.items():
        z = [1] + [0] * ORDER
        scale = 2 if halves else 1
        for i in group * scale:
            x = upper(i, halves) if response else stats(i)[1]
            z = [
                sum(comb(r, j) * x[j] * z[r - j] for j in range(r + 1))
                for r in range(ORDER + 1)
            ]
        for r in out:
            out[r] += count * root(DENS * z[r], r) / scale
    return {r: ALPHA * v / G for r, v in out.items()}


def denoms(mos):
    bars = [(1 / (1 - GUARD), MINP)]
    for p, q in reversed(list(pairwise(GRIDP))):
        a = min(GUARD, *(up(v * root(1 / q, r, 10**6), 10**7) for r, v in mos.items()))
        bars.append((1 / (1 - a), p - q))
    return bars


def quantile(i):
    from bisect import bisect_left

    z = [(P[i][-1], MINP)]
    for p, q in reversed(list(pairwise(GRIDP))):
        k = bisect_left(CDF, ceil(MASS * (1 - q / DENS)))
        z.append((P[i][k], p - q))
    return z


def join(*columns):
    allcuts = {F(0)}
    maps = []
    for col in columns:
        assert all(a[0] >= b[0] for a, b in pairwise(col))
        d = F(0)
        m = {}
        for x, t in col:
            m[d] = x
            d += t
        assert d == 1
        maps.append(m)
        allcuts.update(m)
    allcuts.add(F(1))
    vals = [None] * len(columns)
    for p, q in pairwise(sorted(allcuts)):
        vals = [m.get(p, v) for v, m in zip(vals, maps, strict=True)]
        yield (q - p, *vals)


def integrate(i, row, ds, rs):
    return price_bounds(i, joint(row), ds, rs)


def price_bounds(i, data, ds, rs):
    x = tops([a if i < 2 else b for a, b, h in data], CAP)
    z = tops([h - LO for a, b, h in data], HI - LO)
    y = F(0)
    e = F(0)
    for t, xj, zj, w, d, r in join(x, z, quantile(i), ds, rs):
        ratio = up((xj / ceiling(i, LO + zj)) ** 4, 10**13)
        y += t * w * up(d * ratio, 10**12)
        e += t * w * up(max(F(0), ratio - 1) * r, 10**12)
    return y, e


def report():
    schedule()
    assert F(600 * 251, 250 * Q**64) < F(1, 2**2000)
    mos = total_cost()
    print("central norm millionths", *(ceil(10**6 * m) for m in mos.values()))
    bad = min((m / GUARD) ** k for k, m in mos.items())
    assert bad < F(49, 10**16)
    print("guard loss in 10^-16 units", ceil(10**16 * bad), flush=True)
    ds = denoms(mos)
    rm = total_cost(True)
    print("response norm millionths", *(ceil(10**6 * m) for m in rm.values()))
    rs = denoms(rm)
    totals = [0, 0]
    for i in range(4):
        partial = [0, 0]
        for row, n in rows(i).items():
            costs = integrate(i, row, ds, rs)
            for k, a in enumerate(costs):
                partial[k] += a * n
        for k, u in enumerate(partial):
            partial[k] = PROB * TRANS * BETA * M[i] * u / G
            totals[k] += partial[k]
        print("band", i, *(ceil(x) for x in partial), flush=True)
    extra = failure() + sum(F(1, 2**k) for k in (60, 100, 122, 127, 2000))
    retry = ((S - (1 - GUARD) * G) / S) ** 4096
    assert retry < F(1, 2**490)
    assert extra < F(426789, 10**15)
    print("tariff sums in 10^-13 units", *(ceil(x * 10**4) for x in totals))
    print("exception and guard in 10^-15 units", ceil((extra + bad) * 10**15))
    h3 = totals[0] + (extra + bad + retry) * PROB
    resp = totals[1] + (extra + bad) * 5 * TRANS * S * PROB / G
    print("L3 exhaustion ppb", ceil(h3), "pooled response ppb", ceil(resp))
    assert ceil(h3) == 2429921 and ceil(resp) == 33


if __name__ == "__main__":
    report()
