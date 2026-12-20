"""Checks of colex.py.

1. Small laws (n, k, bits): every rank below 2^bits is unranked with the port of
   stream.rs `unrank`; the mean of prod x over those supports is compared with
   `block_exact` in rationals (must be equal) and with `block` in floating point.
2. Production law: rank_bits = 98; the families partition [0, 2^98); 20,000 random ranks
   and the boundary ranks of every family are unranked and must lie in the family that
   holds their rank; the inclusion probabilities sum to 31.
3. `block` against `block_exact` at the production law on vectors with mixed signs.
"""
import random
from fractions import Fraction
from math import comb

import numpy as np

from colex import BITS, FAMILIES, K, N, block, block_exact, families, inclusion, rank_bits, unrank

rng = random.Random(1)
worst = 0.0
cases = 0
for n, k, bits in [(10, 4, 6), (12, 5, 8), (14, 4, 9), (13, 6, 10), (12, 3, 7), (9, 3, 6), (16, 7, 13)]:
    assert bits <= rank_bits(n, k)
    fams = families(k, n, bits)
    supports = [unrank(r, n, k) for r in range(2**bits)]
    assert all(sum(comb(p, i+1) for i, p in enumerate(s)) == r for r, s in enumerate(supports))
    for _ in range(10):
        x = [Fraction(rng.randint(-8, 8), 8) for _ in range(n)]
        direct = Fraction(0)
        for s in supports:
            p = Fraction(1)
            for t in s:
                p *= x[t]
            direct += p
        direct /= 2**bits
        assert direct == block_exact(x, fams, k, bits)
        worst = max(worst, abs(float(direct)-block(np.array([[float(v) for v in x]]), fams, k, bits)[0]))
        cases += 1
print("small laws: exact equality on", cases, "cases; float error at most", worst)

assert rank_bits() == BITS == 98 and comb(N, K) >= 2**BITS
start = 0
bounds = []
for tops, m, kk in FAMILIES:
    bounds.append((start, start+comb(m, kk), tops, m, kk))
    start += comb(m, kk)
assert start == 2**BITS


def family_of(rank):
    for lo, hi, tops, m, kk in bounds:
        if lo <= rank < hi:
            return tops, m, kk
    raise AssertionError


tests = [rng.randrange(2**BITS) for _ in range(20000)]
for lo, hi, *_ in bounds:
    tests += [lo, hi-1]
for r in tests:
    s = unrank(r)
    tops, m, kk = family_of(r)
    assert sorted(s[kk:]) == sorted(tops) and all(p < m for p in s[:kk]) and len(set(s)) == K
print("production law:", len(FAMILIES), "families,", len(tests), "ranks unranked into their family")
print("families (n, k):", [(m, kk) for _, m, kk in FAMILIES])
inc = inclusion()
assert sum(inc) == K*2**BITS
print("inclusion: site 0", inc[0]/2**BITS, "site 120", inc[120]/2**BITS,
      "sites 121..127", [round(c/2**BITS, 4) for c in inc[121:]])

worst = 0.0
for _ in range(20):
    x = [Fraction(rng.randint(-64, 64), 64) for _ in range(N)]
    worst = max(worst, abs(float(block_exact(x))-block(np.array([[float(v) for v in x]]))[0]))
print("production law: float against exact on 20 mixed-sign vectors, error at most", worst)
