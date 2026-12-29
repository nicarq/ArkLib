import sys
from fractions import Fraction as F
from math import comb, log2
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "l3"))
from bankprice import RESPONSE, price, prior
from certificate import P, cos_range
from lanedensity import charge

assert __debug__


def up(x, m):
    d = (x.numerator.bit_length() - x.denominator.bit_length()) // m
    lo, hi = 0, 2**43
    step = F(2) ** (d - 40)
    assert (hi * step) ** m >= x
    while hi - lo > 1:
        i = (lo + hi) // 2
        if (i * step) ** m >= x:
            hi = i
        else:
            lo = i
    return hi * step


def amp(t):
    x = sum(cos_range((i - j) * t, 16)[1] for i in range(8) for j in range(8))
    return up(F(x, P * 64), 2) if x else 0


A = []
U = [amp(t) if t % 2 or not t else 0 for t in range(16)]
for m in range(1, 5):
    v = [max(U[i], U[i + 8]) ** m for i in range(8)]
    A.append((sum(v), max(sum(v[::2]), sum(v[1::2]))))

assert __debug__
N = 22
vals = range(0, 4 * N, 4)
q = 2**32 - 99
for d in (1, 2, 3):
    assert charge(d) < 2 ** (0, 4, 17, 119)[d]
assert F(2**32, q) ** 2048 * F(1000000002, 1000000000) <= F(10001, 10000)


def primitive(m):
    a, b = A[m - 1]

    def at(v, r):
        t = min(128, v + r)
        c = a - b
        if t == 128:
            u = F(1)
        elif t >= 64:
            u = (b * b + c * c) ** (128 - t) * b ** (2 * (t - 64))
        else:
            u = a ** (128 - t) * b**t
        return F(2) ** (v - 265) * u

    def group(r, j):
        x = sum(up(at(v, r) ** 2, m) * 2 ** (4 * N - v // 4) for v in vals)
        return comb(4, m) * x**m * 2 ** ((4 - m) * (N - j))

    if m == 1:
        return group(0, N) + sum(group(128 - r, r // 4) for r in vals)
    return group(0, 0)


small = 1 + sum(
    F(2) ** (4 * d * N - v + (0, 4, 17)[d] - 128 * d + v) for d in (1, 2) for v in vals
)
octal = sum(F(2) ** (12 * N - v + 2 * (v - 265)) for v in vals)
mixed = sum(4 * F(2) ** (15 * N - v // 4 + 2 * (v - 265)) for v in vals)
other = sum(4 * F(2) ** (14 * N - v // 4 + 2 * (v - 265)) for v in vals)
costs = [octal, mixed, other] + [primitive(m) for m in range(1, 5)]
print([log2(x) / 2 for x in costs])
err = up(sum(costs), 2)
assert small <= F(10001, 10000)


grid = (N - 2) * F(2) ** (96 - 16 * N) * 2401 ** (N - 3) + F(2) ** (-16 * (N - 2))
for a in range(4):
    assert sum(i ^ (1 << a) < 11 and not i & (1 << a) for i in range(11)) >= 3
one = 3 * F(2) ** (48 - 32 * 3) + F(2) ** (-32 * 2)
two = 0
for mask in range(16):
    if mask.bit_count() != 2:
        continue
    z = [sum(i & ~mask == j for i in range(11)) for j in range(16)]
    a = F(1)
    for k in z:
        if k >= 3:
            a *= comb(k, 2) * F(2) ** (-16 * (k - 2)) + F(2) ** (-32 * (k - 1))
    two += a
p = grid + 4 * one + two
prefix = F(10001, 10000) * (small * p + err * up(p, 2))
total = 192 * 18 * prefix / q**4
print("grid", *[log2(x) for x in (grid, one, two, p)])
print("total", log2(prefix), log2(total))
assert p < F(1, 2**38)
assert U[0] == 1 and sum(U[2::2]) == 0
assert err < F(1, 2**21)
assert prefix < F(1, 2**37)
assert total < F(1, 2**154)

combined = total + sum(prior()) + sum(price(RESPONSE, 225))
print("combined", log2(combined))
assert combined < F(1, 2**145)
