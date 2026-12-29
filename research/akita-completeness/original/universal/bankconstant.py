import sys
from fractions import Fraction as F
from math import comb, log2
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "l3"))
from certificate import P, cos_range
from lanedensity import charge

assert __debug__
assert charge(3, 44) < 2**24
N = 26


def up(x, m):
    d = (x.numerator.bit_length() - x.denominator.bit_length()) // m
    lo, hi = 0, 2**43
    step = F(2) ** (d - 40)
    assert (hi * step) ** m >= x
    while hi - lo > 1:
        i = (hi + lo) // 2
        if (i * step) ** m >= x:
            hi = i
        else:
            lo = i
    return hi * step


def amp(t, seq):
    x = sum(
        a * b * cos_range((i - j) * t, 16)[1 if a * b > 0 else 0]
        for i, a in enumerate(seq)
        for j, b in enumerate(seq)
    )
    if not x:
        return F(0)
    return up(F(x, P * len(seq) ** 2), 2)


def top(t, e):
    return amp(t, [1] * 4) * (
        F(max(map(abs, cos_range(t, 32))), P)
        + e * F(max(map(abs, cos_range(8 - t, 32))), P)
    )


s = [amp(t, [-1] * 4 + [0] + [1] * 3) for t in range(16)]
u = [amp(t, [1] * 8) for t in range(16)]
for i in range(2, 16, 2):
    u[i] = F(0)
assert sum(s[::2]) < F(21, 10)
assert sum(top(t, 16) for t in range(0, 16, 2)) < 20


def bound(m):
    a, b, e, t = [
        (2732, 1732, 19, 72),
        (1924, 1000, 13, 60),
        (1550, 1000, 12, 56),
        (1343, 1000, 11, 54),
    ][m - 1]
    a, b, e, t = F(a, 1000), F(b, 1000), F(e, 10), F(t, 10)
    for g, M in [(range(8), a), (range(0, 8, 2), b), (range(1, 8, 2), b)]:
        assert sum(max(u[i], u[i + 8]) ** m for i in g) <= M
        h = sum(max(s[i], s[i + 8]) ** m for i in g)
        assert (up(h, m) + up(F(len(g)), m) * e / 8) ** m <= M * e**m
    assert sum(max(top(i, e), top(i + 8, e)) ** m for i in range(8)) <= t

    def single(v):
        x = F(2) ** (v - 360) * a ** (128 - v) * b**v
        return x * up((t / a) ** (16 * 32), 44)

    v = sum(up(single(j) ** 2, m) * F(2) ** (4 * N - j // 4) for j in range(0, 101, 4))
    return comb(4, m) * v**m * 2 ** ((4 - m) * N)


small = 1 + 26 * (F(2) ** (104 - 128 + 4) + F(2) ** (208 - 256 + 17))
octal = sum(F(2) ** (312 - v + 2 * (119 - 384 + v)) for v in range(0, 101, 4))
mixed = sum(
    4 * F(2) ** (15 * N - v // 4 + 2 * (v - 360)) * up(F(20) ** (32 * 16), 44) ** 2
    for v in range(0, 101, 4)
)
other = sum(
    4 * F(2) ** (14 * N - v // 4 + 2 * (v - 360)) * up(F(20) ** (32 * 16), 44) ** 2
    for v in range(0, 101, 4)
)
costs = [octal, mixed, other] + [bound(m) for m in range(1, 5)]
print([log2(x) / 2 for x in costs])
assert sum(costs) < F(2) ** -50


def price(p):
    return F(10001, 10000) * (small * p + up(p, 2) * F(2) ** -25)


p = 24 * F(2) ** (96 - 16 * N) * 2401 ** (N - 3) + F(2) ** (-16 * (N - 2))
for a in range(4):
    assert sum(i ^ (1 << a) < 13 and not (i & (1 << a)) for i in range(13)) >= 5
single = 5 * F(2) ** (48 - 32 * 5) + F(2) ** (-32 * 4)
double = F(1)
for mask in range(16):
    if mask.bit_count() != 2:
        continue
    z = [sum(i & ~mask == j for i in range(13)) for j in range(16)]
    p0 = F(1)
    for k in z:
        if k >= 3:
            p0 *= comb(k, 2) * F(2) ** (-16 * (k - 2)) + F(2) ** (-32 * (k - 1))
    double = max(double if mask != 3 else F(0), p0)
print([log2(x) for x in [p, single, double]])
print(log2(price(p + 4 * single + 6 * double)))
assert price(p + 4 * single + 6 * double) < F(2) ** -48
