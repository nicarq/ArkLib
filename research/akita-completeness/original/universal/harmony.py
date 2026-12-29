from fractions import Fraction as F
from functools import cache
from math import ceil, isqrt, prod

import cosine as c
from certificate import P, exp_up, power_up

original = c.params.copy()


@cache
def sharp_power(n, r, v):
    return ceil(F(c.D * power_up(ceil(c.G * P), n * r * min(v * v, 48)), P))


c.power = sharp_power
assert __debug__
S = 10**10
K = [12, 16, 24, 32, 40, 48, 64, 80, 96, 112, 128, 160, 192, 224, 256, 320]
C = (28, 7, 3, 1)
assert c.envelope(C) <= 27


def up(a, b):
    return -(-a // b)


def root(q, k):
    x, y = 0, 3 * S
    while y > x + 1:
        z = (x + y) // 2
        if z**k * q.denominator >= S**k * q.numerator:
            y = z
        else:
            x = z
    assert y**k * q.denominator >= S**k * q.numerator
    return y


@cache
def power(k):
    return root(F(2), k)


@cache
def moment(m, k, L, h, kernel=None):
    p = original
    z = (
        (p[m, 64] if k <= 80 else p[m, 128])[L.bit_length() - 1]
        if m in (2, 4, 6)
        else (18 if k <= 80 else 20)
    )
    c.params[m, k] = [z] * 4
    c.moment.cache_clear()
    v = c.moment(m, k, L, h, kernel)
    return min(1, v)


@cache
def seq(M, h, kernel=None):
    d = c.s
    z = [d[64], d[32] + d[96], sum(d) - d[0] - d[64] - d[32] - d[96]]
    v = [S] * 901
    for k in K:
        x = up(
            sum(
                w * root(prod(moment(m, k, L, h, kernel) for m in M), k)
                for w, L in zip(z, (2, 4, 8))
            ),
            sum(d),
        )
        a = power(k)
        for i in range(len(v)):
            if x >= S:
                break
            v[i] = min(v[i], x)
            x = up(a * x, S)
    return v


@cache
def profile(M):
    d = c.s
    A = []
    for h in range(1, 5):
        A.append(
            [
                min(S, isqrt(up(S * (d[0] * S + v * sum(d)), sum(d))) + 1)
                for v in seq(M, h)
            ]
        )
    return [
        min(S, up(sum(v * w for v, w in zip(C, r)) ** 2, S * sum(C) ** 2))
        for r in zip(*A)
    ]


def cap(M, n, t):
    a = profile(tuple(M))
    T = F(t, 10)
    y = exp_up(T) - P
    b = (
        sum(((P + up(y * a[j + 1], S)) ** n) << (900 - j) for j in range(900))
        + (P + y) ** n
    )
    l, h = 0, S
    while h - l > 1:
        m = (l + h) // 2
        if b * exp_up(-T * m / S) ** n << 148 <= P ** (2 * n) << 900:
            h = m
        else:
            l = m
    assert b * exp_up(-T * h / S) ** n << 148 <= P ** (2 * n) << 900
    return h


if __name__ == "__main__":
    for M, t, u, x, y in [
        ((6, 4), 19, 33, 573, 771),
        ((6, 6), 20, 33, 536, 733),
        ((4, 4), 19, 33, 613, 811),
        ((2,) * 6, 36, 44, 334, 535),
        ((2,) * 5, 33, 44, 373, 586),
        ((4,) * 3, 26, 38, 420, 624),
    ]:
        v, w = cap(M, 128, t), cap(M, 64, u)
        print("price", M, v, w, flush=True)
        assert 1000 * v <= S * x and 1000 * w <= S * y
