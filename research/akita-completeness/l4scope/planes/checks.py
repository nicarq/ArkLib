"""Exhaustive checks of the finite facts used in planes.md, on small sizes.

1. The first L supports in colex order are the disjoint union of the families
   produced by the greedy decomposition of L (all L for several small sizes).
2. The family formula for a one-row character equals the brute-force average.
3. Fourier coefficients of the squared balanced digit, and the lattice means.
4. The three hinge inequalities at their equality points.
5. The full-size decomposition: 30 families, total 2^98, coordinate 127 unused.
"""
import cmath
import itertools
import math
from fractions import Fraction as F
from math import comb


def families(n_all, weight, limit):
    out, rest, tops, last = [], limit, [], n_all + 1
    for t in range(weight, 0, -1):
        if rest == 0:
            break
        n = t - 1
        while n + 1 < last and comb(n + 1, t) <= rest:
            n += 1
        if comb(n, t):
            out.append((t, n, tuple(tops)))
        rest -= comb(n, t)
        tops.append(n)
        last = n
    assert rest == 0
    return out


def rank(support):
    return sum(comb(m, i + 1) for i, m in enumerate(sorted(support)))


count = 0
for n_all, weight in [(7, 3), (8, 3), (9, 4), (10, 5), (6, 1), (6, 6)]:
    supports = sorted(itertools.combinations(range(n_all), weight), key=rank)
    assert [rank(s) for s in supports] == list(range(len(supports)))
    for limit in range(1, len(supports) + 1):
        want = set(supports[:limit])
        got = []
        for t, n, tops in families(n_all, weight, limit):
            for low in itertools.combinations(range(n), t):
                got.append(tuple(sorted(low + tops)))
        assert len(got) == len(set(got)) == limit and set(got) == want
        count += 1
print("family decomposition equals the colex initial segment in %d cases" % count)

# One-row character by families against brute force, signs averaged exactly.
n_all, weight, limit = 9, 4, 77
fam = families(n_all, weight, limit)
supports = sorted(itertools.combinations(range(n_all), weight), key=rank)[:limit]
row = [3, -16, 5, 0, 7, -2, 8, 15, -9]
for k in range(1, 17):
    cos = [math.cos(2 * math.pi * k * x / 32) for x in row]
    brute = sum(math.prod(cos[m] for m in s) for s in supports) / limit
    total = 0.0
    for t, n, tops in fam:
        e = [1.0] + [0.0] * t
        for m in range(n):
            for i in range(min(m + 1, t), 0, -1):
                e[i] += cos[m] * e[i - 1]
        total += math.prod(cos[m] for m in tops) * e[t]
    assert abs(total / limit - brute) < 1e-12
    direct = 0.0
    for s in supports:
        for signs in itertools.product([1, -1], repeat=weight):
            direct += cmath.exp(2j * math.pi * k * sum(e * row[m] for e, m in zip(signs, s)) / 32).real
    assert abs(direct / (limit * 2 ** weight) - brute) < 1e-12
print("family character formula matches brute force for 16 frequencies")

# Fourier coefficients of g(x) = bal32(x)^2.
bal = lambda v: (v + 16) % 32 - 16
for k in range(1, 32):
    h = sum(bal(x) ** 2 * math.cos(2 * math.pi * k * x / 32) for x in range(32)) / 32
    assert abs(h - (-1) ** k / (2 * math.sin(math.pi * k / 32) ** 2)) < 1e-9
assert F(sum(bal(x) ** 2 for x in range(32)), 32) == F(171, 2)
for e in range(5):
    step = 2 ** e
    mean = F(sum(bal(x) ** 2 for x in range(0, 32, step)), 32 // step)
    assert mean == F(1024 + 2 * 4 ** e, 12) and mean - F(171, 2) == F(4 ** e - 1, 6)
var = F(sum(bal(x) ** 4 for x in range(32)), 32) - F(171, 2) ** 2
assert var == F(23529, 4)
print("Fourier coefficients, lattice means 171/2 + (4^e-1)/6 and Var g = 23529/4 hold")

# Hinge inequalities are tight at y = 2t, 4t/3, 6t/5.
for t in [F(1), F(7, 3)]:
    assert 4 * t * (2 * t - t) == (2 * t) ** 2
    assert 256 * t ** 3 * (F(4, 3) * t - t) == 27 * (F(4, 3) * t) ** 4
    assert 46656 * t ** 5 * (F(6, 5) * t - t) == 3125 * (F(6, 5) * t) ** 6
print("hinge constants 1/4, 27/256, 3125/46656 are attained")

full = families(128, 31, 1 << 98)
assert len(full) == 30 and sum(comb(n, t) for t, n, _ in full) == 1 << 98
assert full[0] == (31, 126, ()) and all(127 not in tops and n <= 126 for _, n, tops in full)
print("full size: 30 families, total 2^98, first family 31 of [0,126) with mass %.6f, kappa %.6f"
      % (comb(126, 31) / 2 ** 98, comb(128, 31) / 2 ** 98))
