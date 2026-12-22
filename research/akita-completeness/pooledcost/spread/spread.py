from bisect import bisect_right
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import accumulate
from math import ceil
from charged_profiles import DENSITY, pm, t


@cache
def energy_counts(n):
    offsets = Counter()
    weighted = Counter()
    for u in range(-8, 8):
        for v in range(-8, 8):
            i, j = u * u, 2 * v * v
            offsets[i + j] += 1
            weighted[i + j] += n * (32 * i + 96 * j)
    factors = [(i, weighted[i] + i * d, d) for i, d in offsets.items() if i]
    a = [1]
    for r in range(1, 14336 * n + 1):
        b = sum((offset - r * d) * a[r - i] for i, offset, d in factors if i <= r)
        x, y = divmod(b, r)
        assert y == 0 and x >= 0
        a.append(x)
    assert sum(a) == 2 ** (512 * n)
    assert sum(i * x for i, x in enumerate(a)) == 4816 * n * sum(a)
    return a


@cache
def prefix(n):
    counts = energy_counts(n)
    return list(accumulate(counts)), list(
        accumulate(i * a for i, a in enumerate(counts))
    )


def below(n, a):
    if a <= 0:
        return 0
    k = min(14336 * n, a)
    mass, moment = prefix(n)
    return mass[k] * a - moment[k]


def at_least(cap, gap):
    a = cap - gap
    mass = 2**512
    v = (4816 - a) * mass + below(1, a)
    return min(F(1), 8 * DENSITY * F(v, mass * gap))


def at_most(floor, gap):
    return min(F(1), 8 * DENSITY * F(below(7, 7 * floor + gap), 2 ** (7 * 512) * gap))


def spread(shift, off):
    a = shift - off
    v = sum(x * below(7, 7 * (i - a)) for i, x in enumerate(energy_counts(1)) if i > a)
    return min(F(1), 8 * DENSITY * F(v, 2 ** (8 * 512) * 7 * off))


def permitted(k, lo):
    p = t.P[1]
    return min(
        bisect_right(p, 7 * (p[u - 1] - 1) // (k - 1)) - 1 - u
        for u in range(lo, 14337)
        if 7 * (p[u - 1] - 1) < (k - 1) * p[-1]
    )


@cache
def probabilities(lo=3901):
    assert energy_counts(1) == pm.quote.COUNTS
    for base in (96, 104):
        for i in range(4):
            x = (base - 240) % 512 + 512 * i
            assert x % 8 == 0 and x + 7 < 2320
            assert x // 80 == (4, 11, 17, 23)[i]
            assert all((3312 + x + j) % 512 == base + j for j in range(8))
    lower = at_most(lo, 170)
    levels = {0: F(1)}
    for cap in [5500, 5750, 6000, 6250, 6500, 6750, 7000, 7500, 8500, 14336]:
        levels[cap] = min(
            at_least(cap, gap) for gap in (40, 70, 95, 110, 140, 165, 195, 220)
        )
    sizes = {8: F(1)}
    for k in range(2, 9):
        d = permitted(k, lo)
        assert all(
            (k - 1) * t.P[1][min(u + d, 14336)] <= 7 * (t.P[1][u - 1] - 1)
            for u in range(lo, 14337)
        )
        sizes[k - 1] = min(
            F(1), lower + min(spread(d, g) for g in (75, 105, 135, 155, 180, 210))
        )
    return levels, sizes


if __name__ == "__main__":
    assert __debug__
    levels, sizes = probabilities()
    print(
        "level probabilities in ppb", [(y, ceil(10**9 * v)) for y, v in levels.items()]
    )
    print(
        "k, excess energy, probability of fewer than k in ppb",
        [(k, permitted(k, 3901), ceil(10**9 * sizes[k - 1])) for k in range(2, 9)],
    )
    print("mean below 3901, ppb", ceil(10**9 * at_most(3901, 170)))
