from bisect import bisect_left
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations_with_replacement, pairwise
from math import ceil, comb
from os import environ
from pathlib import Path

from shifts import response, t
from charged_profiles import carried, pm
from five_inputs import full, quote
from spread import permitted, probabilities
from pooledcost.sixth.tariff import BANDS, budget
from two_blocks import SCALE, SHIFT, OFFSET
from pooledcost.basis.aggregate import middle

N = 157353
SIZE = 10**9
ROOT = Path(environ["TMPDIR"])
FLOORS = (3, 4, 4, 4, 3, 3, 3, 3)
ETA6 = F(248456, 100000)
ETA4 = F(169771, 100000)
J6 = F(290403, 100000)
J4 = F(243396, 100000)
COEF = SIZE * quote.TRANS * t.BETA / quote.G


@cache
def weight(i):
    return pm.weights(i, False)


@cache
def energy():
    values = [(14336, t.LAST)]
    for p, q in reversed(list(pairwise(t.GRIDP))):
        k = bisect_left(quote.CDF, ceil(quote.MASS * (1 - q / quote.DENS)))
        values.append((k, p - q))
    return values


@cache
def guard():
    return quote.denoms(pm.norms(0, True))


def lost():
    assert t.DENSITY == quote.DENS == F(201, 200) and quote.GUARD == F(4, 5)
    assert t.BETA == F(37, 25000) and quote.TRANS == F(200, 199)
    assert carried.SLOPE == F(2267, 2150400) and carried.SCALE == F(601, 4300800)
    assert carried.ORIGIN == F(6405, 32) and carried.LOW == F(5, 4096)
    assert quote.G == t.S - F(3, 5) * 509958579976
    assert F(251, 250) * 27 * F(1, 2**128) < F(1, 2**120)
    exception = F(636, 10**12) + F(1, 2**39) + F(1, 2**48) + F(1, 2**120)
    exception += (pm.norms(4, False)[24] / quote.GUARD) ** 24
    assert exception >= pm.losses() + F(204, 10**12) + F(1, 2**48)
    return exception * 5 * SIZE * t.S * quote.TRANS / quote.G


@cache
def top_mass(p):
    cost = F()
    for a, w, r in quote.join(weight(1), guard()):
        b = min(p, a)
        cost += b * w * r
        p -= b
        if p == 0:
            break
    assert p == 0
    return 16000 * quote.TRANS * cost / quote.G


def surcharge():
    cdf, limits = probabilities()
    for k in range(2, 8):
        d = permitted(k, 3901)
        assert d > 0
        for u in range(2925, 14337):
            assert (k - 1) * t.P[1][min(14336, u + (3 * d + 3) // 4)] <= 7 * (
                t.P[1][u - 1] - 1
            )
    assert limits[7] == limits[8] == 1
    fees = {0: [0] * 10}
    for line in (ROOT / "two_blocks.log").read_text().splitlines():
        cap, scale, *values = map(int, line.split())
        assert scale == SCALE and len(values) == 8
        fees[cap] = [0, *values, 0]
    cost = F()
    for a, b in pairwise([0, 6000, 6250, 6500, 6750, 7000, 7500, 14336]):
        for k in range(1, 9):
            delta = fees[b][k] - fees[b][k + 1] - fees[a][k] + fees[a][k + 1]
            if delta > 0:
                cost += delta * top_mass(min(limits[k], cdf[a]))
    return cost


def upper_root(v, k):
    return t.root(v, k, 10**4) if v else F()


@cache
def powers(n, p, kind):
    r, _, _ = response(n, p)
    if kind == 2:
        return upper_root(
            sum(comb(4, i) * r[i] * OFFSET ** (4 - i) for i in range(5)), 4
        )
    if kind == 1:
        return upper_root(r[6], 6)
    pt = (
        r[6]
        + F(6, 1000) * upper_root(r[6] ** 5, 6)
        + 15 * N * r[4]
        + 20 * 4300000 * r[3]
        + 45 * N**2 * r[2]
        + 18 * 9520 * N**2 * upper_root(r[2], 2)
        + 9520**2 * 3 * N**2
    )
    return upper_root(pt, 6)


@cache
def high_remainder(p, order):
    _, y, x = response(0, p)
    return carried.LOW * (
        16 * upper_root(y[order], order) + upper_root(x[order], order)
    )


@cache
def sites(p):
    table = list(full.cells(p, False))
    table[1] = middle(p)
    return table


@cache
def resources(counts, p):
    fees = sites(p)
    u, r = (sum(n * f[j] for n, f in zip(counts, fees, strict=True)) for j in range(2))
    w, z = t.new_cells(p, 10)
    return t.up(carried.SLOPE * (u + w)), t.up(
        carried.SCALE * (r + upper_root(w * z, 2))
    )


@cache
def lists(counts, kind, x, y):
    order, eta, diag = (4, ETA4, J4) if kind == 2 else (6, ETA6, J6)
    hs = []
    norms = []
    for p in t.GRIDP:
        h, r = resources(counts, min(p, F(1, 8)))
        norm = (
            (powers(x, p, kind) + powers(y, p, kind)) / 2
            + eta * r
            + diag
            + high_remainder(p, order)
        )
        norms.append(t.up(norm))
        hs.append(h)
    return t.tops(norms, 51000), t.tops(hs, t.HI - carried.ORIGIN)


@cache
def bill(i, weak, counts, x, y):
    kind = 2 if weak else int(i >= 2)
    norms, heights = lists(counts, kind, x, y)
    total = F()
    for mass, w, r, e, v, h in quote.join(weight(i), guard(), energy(), norms, heights):
        height = carried.ORIGIN + h
        if weak:
            z = ((v + max(F(), height - SHIFT - OFFSET)) / SCALE) ** 4
        else:
            z = (v / budget(i, height, e)) ** 6
        total += mass * w * t.up(r * max(F(), z - 1), 10**12)
    return COEF * total


@cache
def columns():
    lanes = Counter(r % 8 for r in range(33, 60))
    assert tuple(lanes[i] for i in range(8)) == FLOORS
    assert 256 * 33 == 6 * 1408 and 256 * 60 == 6 * 2560
    for r in range(33, 60):
        complete = [
            c
            for c in range(1408, 2560)
            if 256 * r <= 6 * c and 6 * c + 5 < 256 * (r + 1)
        ]
        assert len(complete) >= 42
    assert 4 * 42 > 1152 - 1001
    cols = Counter()
    for j, i in enumerate(BANDS):
        v = 171 * (j - 1) % 512
        hi = 171 * (j - 2) % 512
        positions = []
        for w in (v, v + 512):
            rows = [(1024 * b + w - 15808) // 128 for b in range(30)]
            use = [r for r in rows if 33 <= r < 60]
            assert use == [r for r in range(33, 60) if r % 8 == rows[0] % 8]
            assert len({rows.index(r) for r in use}) == len(use)
            positions.append(use[0] % 8)
        g = min(positions)
        assert sorted(positions) == [g, g + 4]
        base = list(full.shape(hi))
        base[6] += 16
        assert sum(base) == 50
        cols[i, 96 <= j < 112, hi // 32, g, tuple(base)] += 1
    assert sum(cols.values()) == 512
    return cols


def scenarios():
    for omit in combinations_with_replacement(range(8), 3):
        values = tuple(a - omit.count(k) for k, a in enumerate(FLOORS))
        assert min(values) >= 0 and sum(values) == 24
        yield values


@cache
def quote_group(g, a, b):
    total = F()
    penalties = Counter()
    for (i, weak, c, key, base), count in columns().items():
        if key != g:
            continue
        defect = list(base)
        defect[5] -= 1
        defect[8] += 1
        assert min(defect) >= 0
        normal = bill(i, weak, base, min(a, b), max(a, b))
        alt = bill(i, weak, tuple(defect), min(a, b), max(a, b))
        total += count * normal
        penalties[c] += count * max(0, alt - normal)
    return total, penalties


def main():
    loss = lost()
    fees = surcharge()
    print(
        "surcharges in ppb, two opening blocks and discarded mass",
        ceil(fees),
        ceil(loss),
        flush=True,
    )
    values = []
    for counts in scenarios():
        total = F()
        penalties = Counter()
        for g in range(4):
            p, q = quote_group(g, counts[g], counts[g + 4])
            total += p
            penalties.update(q)
        cost = max(max(penalties.values()), penalties[1] + penalties[13])
        values.append((total + cost + loss + fees, counts, total, cost))
    assert len(values) == 120
    v, w, normal, extra = max(values)
    print("worst retained counts", *w)
    print("marginal costs and dense replacement", ceil(normal), ceil(extra))
    print("ppb, response and joint L3", ceil(v), 3704842 + ceil(v))
    assert ceil(v) <= 46657 and 3704842 + ceil(v) <= 3751499


if __name__ == "__main__":
    main()
