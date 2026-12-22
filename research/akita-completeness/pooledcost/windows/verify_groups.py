import os
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import accumulate, pairwise
from math import ceil, comb
from pathlib import Path

import verify_prices as old
from bound import C, P
from spread import permitted, probabilities

import early_quotes as e
import grouped as g
from early_quotes import carried, cp, pm, quote, t

LOG = Path(os.environ["TMPDIR"]) / "grouped.log"
Q = 2**32 - 99
BILLION = 10**9
TAU = F(201, 200)
SELECT = F(251, 250)


def physical():
    assert __debug__
    assert TAU == t.DENSITY == quote.DENS == cp.DENSITY
    assert TAU > SELECT * F(2**32, Q) ** (44 * 512 + 24 * 128)
    assert quote.TRANS == F(200, 199) and t.BETA == F(37, 25000)
    assert 2 * 2048 * 4**2 < Q
    assert [i for j, i, shape in pm.columns()] == old.BANDS
    assert list(map(list, t.P)) == P
    for b, r, s, c, i1, i2 in [(14, 66, 77, 4, 12, 268), (15, 96, 107, 2, 710, 966)]:
        for a, u in ((r, i1), (s, i2)):
            assert (12288 + 32 * a) // 1024 == (12288 + 32 * a + 31) // 1024 == b
            assert 16768 + 11 * u == 256 * a + c
    for j in range(128):
        indices = [
            divmod(2048 * u + 16 * j + l, 256) for u in range(11) for l in range(16)
        ]
        assert (
            len(set(indices)) == 176
            and len(set((a // 11, d) for a, d in indices)) == 128
        )
    normal = comb(128, 4) * ((4 * 30**3 + 1) ** 4 - 1) // 2
    setup = 128 * F(5 * 8**10, Q) ** 128 / 5**49
    opening = F(172, 10**17) + SELECT * (
        2 * (setup + F(12 * normal, Q**4)) + 218 * F(1, 2**289)
    )
    assert opening < F(425859, 10**15)
    act = TAU * (
        45 * F(1, 2**63)
        + F(48, Q**4)
        + 12 * F(1, 2**390)
        + 27 * F(1, 16**128)
        + F(1, 2**94)
    )
    assert act < F(1, 2**48)
    print(
        "ordinary opening losses and activation in 10^-15 units",
        ceil(10**15 * opening),
        ceil(10**15 * act),
    )
    g.audit()
    for k, d in enumerate([2933, 1794, 1182, 768, 456, 207, -2], 2):
        assert permitted(k, 3901) == d
    assert probabilities()[1][7] == 1
    print("all source and spread constants checked")


@cache
def reverse_scan(i, lo, budgets):
    grid = [*range(200, 1001, 50), 1100, 1250, 1400, 1557]
    m = 4 if i == 1 else 5
    offset = 19264 + 4816 * (i < 2) + 224 * (i in (1, 2)) + m - 1
    peaks = [(0, 1)] * 76273
    for j, level in reversed(list(enumerate(C))):
        first = max(lo, -(-(50 * j - 49 - offset - 76272) // m))
        for v in range(first, 7601):
            w = m * (P[i][v] - 1)
            if 3 * w >= 5 * level:
                break
            k = 50 * j - 49 - offset - m * v
            assert k > 1557
            if level * peaks[k][1] >= w * peaks[k][0]:
                peaks[k] = level, w
    for h, b in zip(grid, budgets, strict=True):
        assert b > 0
        den = b**4 * 5000
        for k, (p, w) in enumerate(peaks):
            if p:
                assert (5 * p - 3 * w) * den <= 37 * w * ((k - h) * 10000) ** 4
    print("reverse scan", i, lo, flush=True)
    return tuple(zip(grid, (F(b, 10**4) for b in budgets)))


def endpoints(data):
    assert all(a >= b >= 0 and p > 0 for (a, p), (b, q) in pairwise(data))
    result = dict(
        zip(accumulate(t for x, t in data), (x for x, t in data), strict=True)
    )
    assert len(result) == len(data) and max(result) == 1
    return result


def integral(lists):
    tables = [endpoints(data) for data in lists]
    values = [None] * len(tables)
    for hi, lo in pairwise(sorted({0}.union(*tables), reverse=True)):
        values = [m.get(hi, z) for m, z in zip(tables, values, strict=True)]
        yield hi, lo, *values


@cache
def weight(i):
    return [(v * t.M[i], p) for v, p in carried.quantile(i)]


@cache
def guards():
    return quote.denoms(pm.norms(0, True))


@cache
def reverse_column(i, key, weak, knots):
    if len(key) == 2:
        plain, opening, heights = e.single(*key)
    else:
        plain, opening, heights = cp.curves(*key)
    curve = opening if i <= 1 and not weak else plain
    result = F()
    for hi, lo, x, y, r, w in integral([curve, heights, guards(), weight(i)]):
        h = F(6405, 32) + y
        if weak:
            ratio = F(x + max(0, h - 620), 1500)
        else:
            (a, s), (b, u) = next(
                ((a, s), (b, u)) for (a, s), (b, u) in pairwise(knots) if a <= h <= b
            )
            rate = ((b - h) * s + (h - a) * u) / (b - a)
            ratio = x / rate
        unit = F(ceil(10**16 * r * max(F(), ratio**4 - 1)), 10**16)
        result += (hi - lo) * w * unit
    return result * BILLION * F(200, 199) * F(37, 25000) / quote.G


def independent_keys(n, k):
    keys = Counter()
    for j in range(512):
        i = old.BANDS[j]
        v, w = (171 * (j - d) % 512 for d in (1, 2))

        def blocks(x):
            return set(range(15, 22)) if x >= 448 else set(range(16, 23))

        def kind(a):
            if a < 12288:
                return (a // 16) % 3
            if a < 15808:
                return 3 + int(a >= 12288 + 60 * 32) + int(a >= 12288 + 65 * 32)
            if a < 29760:
                return 6
            if 30128 <= a < 30448 or 30464 <= a < 30528:
                return 7
            return 9 if a >= 30536 else 8

        old_cells = [
            kind(1024 * b + x)
            for b in range(30)
            if b not in range(24, 29) and (n < 0 or b not in blocks(v))
            for x in (w, w + 512)
        ]
        hist = tuple(old_cells.count(a) for a in range(10))
        if n < 0:
            assert len(old_cells) == 50
            key = (5, hist)
        else:
            dense = sum(
                kind(1024 * b + x) == 5 for b in blocks(v) for x in (w, w + 512)
            )
            c = n - len(blocks(w) - blocks(v))
            h = ceil(F(c, k))
            assert c >= 0 and dense in (0, 1) and len(old_cells) == 36
            sizes = (10 + 2 * h,) + (2,) * (c - h) + (1,) * (14 - dense - 2 * c)
            key = (hist, sizes, bool(dense), (n, k), (n, k))
        keys[i, key, 96 <= j <= 111] += 1
    assert sum(keys.values()) == 512
    return keys


def reverse_fee():
    cdf, limit = probabilities()

    @cache
    def weights(p):
        return sum(
            max(F(), min(hi, p) - lo) * r * w
            for hi, lo, r, w in integral([guards(), weight(1)])
        )

    fees = {0: [0] * 10}
    for line in (LOG.parent / "weak.log").read_text().splitlines():
        cap, scale, *values = map(int, line.split())
        fees[cap] = [0, *values, 0]
    charge = F()
    for k in range(8, 0, -1):
        previous = 0
        for cap in [6000, 6250, 6500, 6750, 7000, 7500, 14336]:
            delta = (
                fees[cap][k]
                - fees[cap][k + 1]
                - fees[previous][k]
                + fees[previous][k + 1]
            )
            if delta > 0:
                charge += delta * weights(min(limit[k], cdf[previous]))
            previous = cap
    return 16000 * F(200, 199) * charge / quote.G


def independent_loss():
    g4 = pm.norms(4, False)[24]
    current = (g4 / F(4, 5)) ** 24 + F(636, 10**12) + F(1, 2**39) + F(1, 2**48)
    hit = F(
        sum(n for j, n in enumerate(quote.COUNTS) if not 2050 <= j <= 7600), 16**128
    )
    current += 2400 * TAU * hit
    return current * BILLION * 5 * F(200, 199) * t.S / quote.G


def replay():
    price = reverse_fee()
    loss = independent_loss()
    assert price == e.bound.surcharge() and loss == e.bound.exceptions()
    print("fees and losses agree", ceil(price), ceil(loss), flush=True)
    rows = LOG.read_text().splitlines()
    group = -1
    knots = {}
    for line in rows:
        vals = line.split()
        if line.startswith("knots "):
            i = int(vals[1])
            if i == 0:
                group += 1
                lo = (1025, 1537, 2050)[group]
                knots = {}
            knots[i] = reverse_scan(i, lo, tuple(map(int, vals[3:])))
        if line.startswith("mode "):
            n, k = map(int, vals[1:3])
            assert lo == int(vals[5])
            keys = independent_keys(n, k)
            col = sum(
                m * reverse_column(i, key, weak, knots[i])
                for (i, key, weak), m in keys.items()
            )
            assert int(vals[-1]) == ceil(col)
        if line.startswith("with exceptions"):
            total = ceil(col + loss + price)
            print("reverse integration", lo, n, k, total, flush=True)
            assert total == int(vals[2])
    assert group == 2


if __name__ == "__main__":
    physical()
    old.minorants()
    old.weak()
    replay()
