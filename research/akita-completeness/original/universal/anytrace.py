from fractions import Fraction as Q
from functools import cache
from math import ceil, comb

import earlytrace as a
import genc
import generaltrace as g

assert __debug__
D = 10**8


@cache
def power(h, t):
    return ceil(
        D * a.ex(-Q(16 * 149, 100000) * min(120, ((h * t + 128) % 256 - 128) ** 2))
    )


def root(x, n):
    z = int(float(x) ** (1 / n) * D + 1)
    while Q(z, D) ** n < x:
        z += 1
    return Q(z, D)


def multipliers(h):
    p = Q(49, 200)
    r = Q(2473, 1000)
    values = [Q(1)] + [
        Q(sum(comb(n, i) * power(h, n - 2 * i) for i in range(n + 1)), D * 2**n)
        for n in range(1, 45)
    ]
    best = Q(1)
    prior = {}
    for m in range(2, 45, 2):
        if h <= 5:
            u = max(root(values[n], n) for n in range(1, m + 1))
            best = min(best, (u**31 * (1 + Q(246, 1000) * (1 / u - 1)) ** 48) ** m)
        if m <= 36:
            q = sum(
                comb(m, i) * p**i * (1 - p) ** (m - i) * values[i] for i in range(m + 1)
            )
            best = min(best, r**m * q**80)
        prior[m] = root(best, 16)
    return prior


@cache
def table():
    return [multipliers(h) for h in range(1, 129)]


@cache
def low(i, m):
    s = Q(i, 10**8)
    x = 32768 * s

    def one(b):
        coeff = genc.coeff(b)
        return coeff[0] + 2 * sum(u[m] * c for u, c in zip(table(), coeff[1:]))

    return a.logup(one(x) ** 4 * one(2 * x) ** 12) + Q(1, 1000)


@cache
def walk(i):
    s = Q(i, 10**8)
    return a.logup(
        sum(a.ex(917504 * s * a.digit(z) / 256) ** 256 for z in range(0, 256, 8)) / 32
    ) + Q(1, 1000)


@cache
def lm(i, m):
    return min(low(i, m), walk(i)) if m else walk(i)


@cache
def hbound(k):
    u = Q(max(76, min(99, 100 - round(146 / (k + 1)))), 100)
    y = Q(21, 40) * 52100 * (k + Q(".001") + Q("1.54") * a.logup(1 / (1 - u))) / u
    return min(
        58730000,
        min(
            ceil((917504 * a.hconst(b) + y * 10**6) / b)
            for b in range(42000, 65001, 500)
        ),
    )


def bins(m):
    grid = {
        i: lm(i, m) + a.opening(Q(i, 10**8)) for i in [1, 2, 3] + list(range(5, 161, 5))
    }
    return tuple(
        3440000
        + hbound(k)
        + min(167910000, min(ceil((v + k) * 10**8 / i) for i, v in grid.items()))
        for k in range(1, 100)
    ) + (230080000,)


def verify():
    p = Q(49, 200)
    assert max(
        comb(48, 31 - i) / (2**98 * p**i * (1 - p) ** (80 - i)) for i in range(32)
    ) < Q(2473, 1000)
    assert a.eta**2048 * Q(1000000002, 10**9) * a.ex(-Q(".001")) < 1
    assert Q(1000000002, 10**9) * a.ex(-Q(".001")) < 1
    assert (
        min(sum(((8 * j + t) % 11 < 8) * 16 for t in range(8)) for j in range(11)) == 80
    )


def main():
    verify()
    genc.verify()
    jobs = [(0, 20, 62, 28), (20, 100, 58, 38)]
    for m in [44, 24, 8, 4, 2, 0]:
        E = bins(m)
        assert sorted(E) == list(E)
        print("E", m, E[:6], flush=True)
        for M in (6, 1, 0):
            for N in (7, 16, 23):
                print(
                    "price",
                    m,
                    M,
                    N,
                    ceil(100 * g.price(E, M, 1324000000, N, jobs)),
                    flush=True,
                )


if __name__ == "__main__":
    main()
