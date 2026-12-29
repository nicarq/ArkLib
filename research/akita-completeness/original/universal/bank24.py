import sys
from fractions import Fraction as F
from math import comb, log2, prod
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "l3"))
from bankprice import RESPONSE, price, prior
from certificate import P, cos_range
from lanedensity import charge

assert __debug__
q = 2**32 - 99
J = 24
N = 22
for d in (1, 2, 3):
    assert charge(d, J) < 2 ** (0, 4, 7, 60)[d]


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
        x = F(2) ** (v - 324) * a ** (128 - v) * b**v
        return x * (t / a) ** 16

    v = sum(up(single(j) ** 2, m) * F(2) ** (4 * N - j // 4) for j in range(0, 85, 4))
    return comb(4, m) * v**m * 2 ** ((4 - m) * N)


T = up(
    prod(
        sorted(
            [
                sum(top(t, 1 + i * sum(s[::2])) for t in range(0, 16, 2))
                for i in range(8)
            ]
            * 4,
            reverse=True,
        )[:J]
    )
    ** 16,
    J,
)
assert T < 2**58
R = T * F(2) ** (-324)
vals = range(0, 85, 4)
small = 1 + sum(
    F(2) ** (4 * d * N + (0, 4, 7)[d] - 128 * d) for d in (1, 2) for v in vals
)
octal = sum(F(2) ** (12 * N - v + 2 * v) * R**2 for v in vals)
mixed = sum(4 * F(2) ** (15 * N - v // 4 + 2 * v) * R**2 for v in vals)
other = sum(4 * F(2) ** (14 * N - v // 4 + 2 * v) * R**2 for v in vals)
costs = [octal, mixed, other] + [bound(m) for m in range(1, 5)]
print([log2(x) / 2 for x in costs])
err = up(sum(costs), 2)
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


def tail(v):
    return min(1, F(2) ** ((0, 4, 7)[(v + 127) // 128] - v))


def rank(m, k):
    even = tail(256)
    for d in (0, 1):
        for i, r in enumerate((0, 57, 89, 105, 113)):
            even += tail(128 * d + r) * F(2) ** (-8 * m * (k * (1 - d) + max(0, k - i)))
    even *= F(2) ** (-8 * m * k)
    odd = R * (
        2**39 + 2**71 * (F(2) ** (-64) if k == 2 else F(2) ** (-22) + F(2) ** (-12) / 4)
    )
    return 12 * comb(16, m) * comb(4, k) * 2 ** (12 * k * (4 - k)) * (even + odd)


def pair():
    even = tail(256)
    for d in (0, 1):
        for r in range(128):
            even += tail(128 * d + r) * F(2) ** (
                -4 * (15 * (1 - d) + max(0, (123 - r) // 8))
            )
    even *= F(2) ** (-60)
    odd = sum(R * F(2) ** (8 * l + 7 - 4 * max(l - 1, 0)) for l in range(16))
    return 12 * 16 * 2 * 8**4 * (even + odd)


ranks = [F(10001, 10000) * x for x in (rank(11, 1), rank(8, 2), pair())]
print("ranks", [log2(x) for x in ranks])
combined = F(1, 2**153) + sum(ranks) + sum(prior()) + sum(price(RESPONSE, 225))
print("combined", log2(combined))

for c in range(256):
    starts = [(8 * (u - 16768)) % 11 for u in range(16768, 28032) if u % 256 == c]
    assert sorted(starts) == sorted(list(range(11)) * 4)
assert F(2**32, q) ** 2048 * F(1000000002, 1000000000) < F(10001, 10000)
assert err < F(1, 2**19)
assert total < F(1, 2**153)
assert sum(ranks) < F(1, 2**153)
assert combined < F(1, 2**145)
