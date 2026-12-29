from fractions import Fraction as F
from functools import cache
from itertools import product
from math import comb, factorial

from ray import N, conv, rho

assert __debug__


def cyclic(x, y):
    return [sum(a * y[(j - i) % 16] for i, a in enumerate(x)) for j in range(16)]


@cache
def ix(u):
    return [sum((u * i - j) % 16 == 0 for i in range(-4, 4)) for j in range(16)]


@cache
def prices(vals):
    P = [0] * 9
    Q = [0] * 9
    for signs in product([1, -1], repeat=3):
        f = ix(vals[0])
        for x, s in zip(vals[1:], signs):
            f = cyclic(f, ix(x * s))
        for shift, z in [(0, P), (8, Q)]:
            h = [
                sum(p * ((i + shift + 8) % 16 - 8) ** (2 * j) for i, p in enumerate(f))
                for j in range(9)
            ]
            h = conv(h, h)
            h = conv(h, h)
            t = [x * 2**j for j, x in enumerate(h)]
            score = conv(conv(t, t), conv(t, h))
            for j in range(9):
                z[j] += score[j]
    return P, Q


@cache
def folded():
    v = [1] + [0] * 8
    l = [v]
    for _ in range(32):
        w = [0] * 9
        for i, x in enumerate(v):
            w[abs(i - 1)] += x
            w[min(i + 1, 15 - i)] += x
        v = w
        l.append(v)
    return l


@cache
def combine(r, s):
    a = {}
    for i in range(9):
        for j in range(i, 9):
            z = [
                sum(
                    comb(k, h)
                    * r**h
                    * s ** (k - h)
                    * (
                        folded()[h][i] * folded()[k - h][j]
                        + (i != j) * folded()[h][j] * folded()[k - h][i]
                    )
                    for h in range(k + 1)
                )
                for k in range(33)
            ]
            a[i, j] = z
    return a


def bounds(n, r, m, s):
    h = [0] * 9
    for (i, j), a in combine(n - r, r).items():
        for (k, l), b in combine(m - s, s).items():
            c = conv(a, b)
            p, q = prices(tuple(sorted((i, j, k, l))))
            y = 2 * (N - n - m)
            w = [
                sum(comb(u, t) * c[t] * y ** (u - t) for t in range(u + 1))
                * (2 * N) ** (32 - u)
                for u in (30, 31, 32)
            ]
            for x in range(9):
                h[x] += (q if (i + j + k + l) % 2 == 0 else p)[x] * (
                    w[0] + w[2] + 2 * w[1]
                )
    return [
        (F(x, 4 * 8 * 2**192 * (2 * N) ** 32 * 28**i) * rho**64 + F(64**i, 10**5))
        * 224 ** (2 * i)
        * factorial(i)
        * F(comb(N, 31), 2**98)
        for i, x in enumerate(h)
    ]
