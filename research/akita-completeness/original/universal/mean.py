import sys
from fractions import Fraction as Q
from functools import cache
from math import ceil
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "l3"))
from certificate import CYL, MASS, P, cos_range, exp_up
from earlier import abs_hat

assert __debug__
assert all(n >= 121 and 1000 * k >= 239 * n for n, k, _, _ in CYL[:3])
assert sum(c for *_, c in CYL[3:]) * 10000 < MASS * 12
D = 10**21


def rounded(a, b=D):
    return (a + b - 1) // b


@cache
def cost(f, m):
    lo, hi = cos_range(4 * f)
    z = Q(m * (max(-lo, hi) - P), 1000 * P)
    assert z <= 0
    return rounded(exp_up(z) * D, P)


def points(f, m):
    a = [cost((f * x) % 256, m) for x in range(-8, 8)]
    b = [
        rounded(cost(f * (x + y) % 256, m) * cost(f * (x - y) % 256, m))
        for x in range(-8, 8)
        for y in range(-8, 8)
    ]
    return a, b


def upper(f, m, t):
    n = 2 * t + 20
    a, b = points(f, m)
    u, v = a[:], b[:]
    num = 1
    den = 1
    total = D
    for i in range(1, n + 1):
        x, y = rounded(sum(u), 16), rounded(sum(v), 256)
        H = max(x ** (32 - j) * y ** (48 - a0 + j) for j in (0, a0))
        denom = D ** (80 - a0)
        num *= t
        den *= i
        total += rounded(H * num * D, denom * den)
        if i == n:
            total += rounded(H * exp_up(t) * D, denom * P)
        u = [rounded(w * p) for w, p in zip(u, a)]
        v = [rounded(w * p) for w, p in zip(v, b)]
    return total


def tail(f, m, t):
    val = upper(f, m, t)

    def ok(z):
        return (val * exp_up(-Q(t * z, 100000))) ** 128 * 2**164 <= (D * P) ** 128

    a, b = 0, 100000
    while a + 1 < b:
        h = (a + b) // 2
        if ok(h):
            b = h
        else:
            a = h
    assert ok(b)
    return b


f = [
    ((j + 8) % 16 - 8) ** 2 + (((j + 8) // 16 + 8) % 16 - 8) ** 2 - 43
    for j in range(256)
]
amp = [abs_hat(f, j) for j in range(256)]
assert sum(amp) < 112 and amp[128] == Q(1, 2)
c = sum(amp[j] for j in (1, 127, 129, 255))
assert c < Q(27)
assert 109 * 64 * 5 * 2 < 2**17
assert Q(2**32, 2**32 - 99) ** 2048 < Q(101, 100)

for m, t in [(4, 38), (6, 45), (8, 58), (10, 80), (12, 100)]:
    bound = Q(1, 2) + 112 * Q(12, 10000)
    for a0, r, weight in [(2, 246, CYL[0][3]), (7, 239, CYL[1][3] + CYL[2][3])]:
        assert CYL[0][1] * 1000 >= 246 * CYL[0][0]
        val = 0
        for j in range(1, 65):
            z = tail(
                j, m * r, t if j == 1 else 100 if j <= 3 else 45 if j % 8 == 0 else 75
            )
            val += sum(
                amp[k] for k in range(256) if min(k % 128, 128 - k % 128) == j
            ) * Q(z, 100000)
        bound += weight * val / MASS
    B = Q(9632) + 224 * bound
    selected = B * Q(10000000000, 9952801939)
    assert ceil(selected) == {4: 11924, 6: 11113, 8: 10672, 10: 10428, 12: 10296}[m]
    print(m, ceil(B), ceil(selected), flush=True)
assert Q(101, 100) * 2**17 * Q(1, 2**164) + Q(1, 2**320) < Q(1, 2**146)
