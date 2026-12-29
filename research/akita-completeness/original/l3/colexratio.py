from fractions import Fraction as F
from functools import cache
from math import ceil, comb

from certificate import CYL, MASS, P, exp_up, power_up, up

assert __debug__


@cache
def extremes():
    vectors = []
    for i in range(124):
        for j in range(4):
            for r in range(2):
                marked = (*range(i), *range(123, 123 + j), *range(126, 126 + r))
                row = [0] * 32
                for n, k, f, _ in CYL:
                    free = sum(t < n for t in marked)
                    fixed = len(set(f).intersection(marked))
                    for l in range(min(free, k) + 1):
                        row[fixed + l] += comb(free, l) * comb(n - free, k - l)
                assert sum(row) == MASS
                vectors.append((i, j, r, tuple(reversed(row))))
    return tuple(vectors)


def prices(B, e):
    t = F(e, 12 * 256) * B / P * F(21, 25)
    return (
        F(245599, 10**6) - F(1487, 10**6) * t,
        F(216809, 10**6) - F(1260, 10**6) * t + F(5 * B, 1000 * P),
        F(118778, 10**6) + F(2 * B, 1000 * P),
    )


@cache
def ratio(B, pr):
    def powers(t, n):
        a = [P]
        q = P + int(t * B)
        for _ in range(n):
            a.append(a[-1] * q // P)
        return a

    f, g, h = [powers(t, m) for t, m in zip(pr, (123, 3, 1), strict=True)]
    best = P
    for i, j, r, row in extremes():
        x = 0
        for a in row:
            x = a * P + up(x * (P + B), P)
        best = max(best, up(x * P**3, MASS * f[i] * g[j] * h[r]))
    return best


def logupper(x):
    z = F(1, 9)
    for i in range(8, 0, -1):
        z = F(1, i) - x * z
    return F(ceil(x * z * P), P)


@cache
def logprice(bigs, e, z):
    B = max(bigs)
    if B == 0:
        return P, (F(0),) * 17, F(0)
    pr = prices(B, e)
    K = power_up(ratio(B, pr), 12)
    a, b, c = pr
    assert 0 < c <= b <= a < 1 and B <= P
    d = 1 + 3 * (a - b) / (a * (1 + F(B, P) * b)) + (a - c) / (a * (1 + F(B, P) * c))
    L = tuple(logupper(F(v, P) * a) for v in bigs)
    H = max(L[i] * 256 / i**2 for i in range(1, 17))
    assert H >= max(L) and H > 0
    cost = max(0, (1 - F(exp_up(-12 * d * H), P)) / (1536 * H))
    assert (768 * H + 2) * cost <= 1
    return K, L, cost
