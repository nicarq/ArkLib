from fractions import Fraction as Q
from functools import cache
from math import comb

import earlytrace as a
from certificate import P, exp_up
from earlier import abs_hat

assert __debug__


def verify():
    for h in range(1, 129):
        t = min(120, h * h)
        assert abs_hat([1] * 8, h) * a.ex(Q(157 * t, 100000)) <= 1
    assert (1 + 63 * a.ex(-Q(157 * 960, 100000))) * a.ex(Q(149 * 960, 100000)) <= 64
    for h in range(1, 129):

        def f(n, h=h):
            return (
                sum(
                    comb(n, r)
                    * a.ex(
                        -Q(16 * 149, 100000)
                        * min(120, ((h * (n - 2 * r) + 128) % 256 - 128) ** 2)
                    )
                    for r in range(n + 1)
                )
                / 2**n
            )

        if h <= 4:
            v = Q(
                max(
                    next(j for j in range(1, 10001) if f(n) <= Q(j, 10000) ** n)
                    for n in range(1, 5)
                ),
                10000,
            )
            z = (v**31 * (1 + Q(".246") * (1 / v - 1)) ** 48) ** 4
        else:
            t = Q(1, 5)
            g = sum(comb(4, n) * (2 * t) ** n * f(n) for n in range(5))
            z = g**80 * (1 + 2 * t) ** (4 * 48) / (2**129 * t**31) ** 4
        assert z * a.ex(16 * value(h)) <= 1, h
    assert (
        min(sum(((8 * i + j) % 11 < 8) * 16 for j in range(8)) for i in range(11)) == 80
    )


def value(h):
    return Q([0, 105, 340, 600, 810, 1200, 1700, 2100][min(h, 7)], 1000)


@cache
def coeff(t):
    u = [exp_up(t * a.digit(i)) for i in range(256)]
    l = [P * P // exp_up(-t * a.digit(i)) for i in range(256)]
    loss = Q(sum(x - y for x, y in zip(u, l)), 256)
    return [Q(sum(u), 256 * P)] + [(abs_hat(u, i) + loss) / P for i in range(1, 129)]


@cache
def power(h, m):
    return a.ex(-value(h) * m)


@cache
def cell(t, m):
    v = coeff(t)
    return v[0] + 2 * sum(v[i] * power(i, m) for i in range(1, 129))


@cache
def cost(i, m):
    t = 32768 * Q(i, 10**8)
    return a.logup(cell(t, m) ** 4 * cell(2 * t, m) ** 12) + Q(".0006")


@cache
def grid(delta):
    g = {}
    for i in range(5, 161, 5):
        base = cost(i, 11)
        worst = max((cost(i, 11 - j) - base) / j for j in range(1, 12))
        extra = min(worst * Q(22 * delta, 1024), Q(117440512 * i, 10**8) - base)
        g[i] = base + extra + a.opening(Q(i, 10**8))
    return g


if __name__ == "__main__":
    verify()
    for d in (0, 4, 14, 21, 42, 84):
        g = grid(d)
        print(
            d,
            [int(a.bounds(g, k)[0] * 1000) for k in (1, 2, 5, 10, 20, 35, 50)],
            flush=True,
        )
