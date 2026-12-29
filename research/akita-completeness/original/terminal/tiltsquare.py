from fractions import Fraction as F
from functools import cache
from math import ceil, comb, factorial, isqrt

from law import exp
from spreadH import F4, K_MAX, RE, RM, VL, VM, C, convolution

assert __debug__
N = 120
MAX_Q = 6
BASE = 10**10


def root(n):
    return isqrt(n - 1) + 1 if n else 0


def relaxed(p, q, r):
    assert p >= 12 and q >= 15 and r >= 0
    v = VM + 30 * (p - 12)
    f = min(855**4, 26250000 + 441000 * (p - 12) + 11200 * q * root(q) + 2000 * r)
    return min(v, 855**2), ceil(F(11, 5) * f)


def residual(v):
    return ceil((F(root(v), 16) + F(50, 256)) ** 2)


@cache
def remainder():
    sigma = F(85 * 112 * K_MAX, 2 * 65536)
    bound = 2 * (855 + RM + RE)
    d = 1 - 2 * (4 * MAX_Q) * 6 * C * 2 * sigma
    assert d > 0
    assert exp(4 * MAX_Q * C * bound**2 * F(6, 5), True) / d < 2 ** (2 * (N + 1 - 46))
    return F(1, 2**46)


def multiply(x, y):
    out = [[0] * len(x[0]) for _ in range(len(x) + len(y) - 1)]
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            out[i + j] = [
                p + q for p, q in zip(out[i + j], convolution(a, b), strict=True)
            ]
    return out


def coeff(x):
    return [x[: 2 * N + 1], [0] + [root(x[2 * i]) for i in range(1, 2 * N + 1)]]


@cache
def series(k, v, f):
    assert 0 <= k <= K_MAX
    vraw = ceil(F(85 * 112 * k, 2 * 65536))
    ve = residual(v)
    l = [1, 0]
    m = [1, 0, v, root(v * f)] + [f * RM ** (i - 4) for i in range(4, 4 * N + 1)]
    h = [1, 0]
    a = 1
    for i in range(1, 2 * N + 1):
        a *= 2 * i - 1
        l.extend([a * VL**i, 0])
        hi = min(
            2 ** (2 * i - 1) * (a * vraw**i + ve * RE ** (2 * i - 2)),
            (root((2 * i - 1) * vraw) + RE) ** (2 * i),
        )
        h.extend([hi if i > 1 else (root(vraw) + root(ve)) ** 2, 0])
    for i in range(3, 2 * N, 2):
        h[i] = root(h[i - 1] * h[i + 1])
    a = multiply(coeff(l), multiply(coeff(m), coeff(h)))
    return multiply(a, a)


def price(k, v, f, q=5):
    assert 0 < q <= MAX_Q
    z = series(k, v, f)
    weights = [
        F(512 * factorial(i), q * factorial(2 * i)) * (4 * q * C) ** i
        for i in range(1, N + 1)
    ]

    def entry(j):
        w = sum(z[j][2 * i] * weights[i - 1] for i in range(1, N + 1))
        return F(ceil((w + F(512, q) * comb(6, j) * remainder()) * BASE), BASE)

    return tuple(entry(j) for j in range(7))


def mixed(a, delta):
    return sum(w * delta**i for i, w in enumerate(a))


def verify():
    for v, f, pairs in [
        (VM, F4, [(1000, 3942), (K_MAX, 4598)]),
        (*relaxed(24, 60, 5000), [(1000, 4402), (K_MAX, 5068)]),
        (*relaxed(30, 100, 20000), [(1000, 4878), (K_MAX, 5557)]),
        (*relaxed(40, 250, 50000), [(1000, 5826), (K_MAX, 6558)]),
    ]:
        for k, limit in pairs:
            a = price(k, v, f)
            L = [ceil(1000 * mixed(a, F(i, 100))) / 1000 for i in (0, 4, 6, 10, 20)]
            assert mixed(a, F(6, 100)) <= F(limit, 1000)
            print(k, v, f, *L)
    for k in (1000, K_MAX):
        a = price(k, VM, F4)
        print("coefficients", k, *[ceil(1000 * t) / 1000 for t in a])


if __name__ == "__main__":
    verify()
