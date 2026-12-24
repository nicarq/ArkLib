"""Adaptive completeness numbers for s10. Run: python3 -I numbers.py > numbers.log"""
from fractions import Fraction as F
from decimal import Decimal, getcontext
import math
getcontext().prec = 120

def log2(x):  # x: Fraction > 0
    return float((Decimal(x.numerator).ln() - Decimal(x.denominator).ln()) / Decimal(2).ln())

# upper bounds as exact rationals
B = F(451487605665, 10**12)
# e^-128 upper bound: Decimal exp rounded up
e128 = Decimal(-128).exp()
e128_up = F(int(e128.scaleb(140)) + 1, 10**140)
assert Decimal(e128_up.numerator) / Decimal(e128_up.denominator) >= e128
N_d = 50_721_536
eps_pow = 6_419_200 * e128_up
eps_samp = 91_652_480 * F(99, 2**32) ** 8
eps_coll = F(N_d**2, 2**257)
eps0 = B**256 + eps_pow + eps_samp + eps_coll
eps_cond = B**256 + eps_pow + eps_samp
print("log2 eps(0)    = %.6f" % log2(eps0))
print("log2 eps_cond  = %.6f  (B^256 + eps_pow + eps_samp, the per-root term the proof needs)" % log2(eps_cond))
assert eps0 < F(1, 2) ** 162 * F(9659, 10000)  # 2^-0.05 = 0.96593..., so eps(0) < 2^-162.05

def eps_dig(Q):
    N = Q + N_d
    exact = F(N * (N - 1), 2 * 2**256) + F(N * Q, 2**256)
    simple = F(3 * N * N, 2**257)
    assert exact <= simple
    return simple

for e in (0, 40, 64, 80):
    Q = 2**e if e else 0
    ed = eps_dig(Q)
    tot = (Q + 1) * eps0 + ed
    print("Q = 2^%-2d: log2 (Q+1)eps(0) = %.5f; log2 eps_dig = %.3f; log2 eps_ad = %.5f" %
          (e, log2((Q + 1) * eps0), log2(ed), log2(tot)))
assert (2**64 + 1) * eps0 + eps_dig(2**64) < F(1, 2**98)
assert (2**80 + 1) * eps0 + eps_dig(2**80) < F(1, 2**82)
print("PASS eps_ad(2^64) < 2^-98 and eps_ad(2^80) < 2^-82")

# largest Q with eps_ad(Q) <= 2^-64 and <= 2^-40
for t in (40, 64):
    lo, hi = 0, 2**170
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if (mid + 1) * eps0 + eps_dig(mid) <= F(1, 2**t): lo = mid
        else: hi = mid
    print("largest Q with eps_ad(Q) <= 2^-%d: 2^%.3f" % (t, math.log2(lo)))

# grinding attack lower bound through one proof-of-work site (target g = 12 from the cited U7 figure 2^19 = 2^(g+7))
g = 12
# log2 (1-2^-g)^(2^(g+7)) by a 120-digit decimal logarithm; no exact power is formed
lp = float(Decimal(2 ** (g + 7)) * (Decimal(2**g - 1) / Decimal(2**g)).ln() / Decimal(2).ln())
print("one search at g = 12 fails with probability 2^%.3f ((1-2^-g)^(2^(g+7)))" % lp)
for e in (64, 80):
    print("Q = 2^%d H_FS queries, about 2^%d candidates at an expected 2^%d queries each: success about 2^%.2f" % (e, e - g, g, e - g + lp))

# forking bound: Q*sqrt(Adv) with Adv <= t/2^169.07
for e in (30, 40, 64):
    adv_log = (e + 1) - 169.07
    print("forking term at Q = 2^%d with Adv <= 2^(%d+1-169.07): log2 = %.2f" % (e, e, e + adv_log / 2))
print("all checks passed")
