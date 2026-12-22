from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import comb

from chunks import BAD, DENSITY, candidates, count, layers, shifts
from span import deg, dist


@cache
def aligned_even(n, k, counts):
    d = sum(counts)
    assert d <= n
    den = 1 << max(counts)
    jumps = Counter()
    for c in counts:
        j = 0
        for i in range(c):
            j += comb(c, i) * (den >> c)
            jumps[j] += 1
    total = x = u = 0
    for y, q in sorted(jumps.items()):
        total += comb(n - u, k) * (y - x)
        x = y
        u += q
    total += comb(n - u, k) * (den - x)
    assert u == d
    return Q(total, den)


@cache
def shifted(starts, length):
    assert (
        len(set().union(*(shifts(i, length) for i in starts))) == len(starts) * length
    )
    return sum(
        aligned_even(n, k, tuple(sorted(count(n, i, length) for i in starts)))
        for n, k in layers()
    )


@cache
def many(u, v):
    two = max(
        shifted(tuple(sorted((s + x, (s + x + y) % 128))), 16)
        for x, y in candidates(u, v)
        for s in range(0, 128, 8)
    )
    six = max(
        shifted(tuple(sorted((s + u - 16 * a) % 128 for a in range(6))), 16 + u - v)
        for s in range(0, 128, 8)
    )
    return tuple(x * DENSITY / 2**98 + 8 * BAD for x in (two, six))


def mul(q):
    D = dist()
    v = [Q(0), Q(0)]
    for (g, j), z in D.items():
        if not z[q]:
            continue
        costs = many(deg(g & -g), j) if g else (1, 1)
        for i, x in enumerate(costs):
            v[i] += Q(z[q], 128**q) * x
    return v


if __name__ == "__main__":
    for u in range(8):
        print(u, *(round(float(x), 6) for x in many(0, u)))
    for k in (1, 2, 3, 4, 6):
        print("power", k, *map(float, mul(k)))
