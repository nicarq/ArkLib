from fractions import Fraction as Q
from functools import cache
from math import comb

import earlytrace as a
import genc
from certificate import CYL, MASS, P, exp_up

assert __debug__
p = Q(241, 1000)
T = tuple(
    exp_up(-Q(16 * 149, 100000) * min(120, ((i + 128) % 256 - 128) ** 2))
    for i in range(256)
)


def verify():
    for j in range(1, 124):
        D = range(123 - j, 123)
        m = sum(
            comb(n - sum(i < n for i in D), k)
            for n, k, f, _ in CYL
            if all(i not in D for i in f)
        )
        assert m <= MASS * (1 - p) ** j
    assert MASS == 1 << 98 and 80 - (128 - 123) == 75
    assert a.eta**2048 * Q(1000000002, 10**9) * a.ex(-Q(1, 10000)) <= 1


@cache
def tap(h, k):
    return Q(sum(comb(k, j) * T[(h * (k - 2 * j)) % 256] for j in range(k + 1)), P << k)


@cache
def last(h):
    b = max(2 * T[r] + T[(r + h) % 256] + T[(r - h) % 256] for r in range(256))
    return Q(b, 2 * P) ** 80 / 2**50


@cache
def exposure(h, n):
    assert n > 0 and n % 2 == 0 and n <= 44
    v = Q(0)
    y = Q(0)
    for k in range(n, -1, -1):
        y = max(y, tap(h, k))
        v += comb(n, k) * p**k * (1 - p) ** (n - k) * y
    upper = min(v**75, last(h))
    z = 1 << 36
    x = int(float(upper) ** (1 / 16) * z) + 1
    while Q(x, z) ** 16 < upper:
        x += 1
    return min(Q(1), Q(x, z))


@cache
def cell(t, n):
    v = genc.coeff(t)
    return v[0] + 2 * sum(v[i] * exposure(i, n) for i in range(1, 129))


@cache
def cost(i, n):
    t = 32768 * Q(i, 10**8)
    top = Q(117440512 * i, 10**8)
    if n <= 1:
        return top
    x = a.logup(cell(t, n) ** 4 * cell(2 * t, n) ** 12) + Q(1, 10000)
    return min(x, top)


@cache
def grid(n):
    return {i: cost(i, n) + a.opening(Q(i, 10**8)) for i in range(5, 161, 5)}


if __name__ == "__main__":
    verify()
    for n in (44, 40, 32, 24, 16, 12, 8, 6, 4, 2, 0):
        g = grid(n)
        print(n, [float(a.bounds(g, k)[0]) for k in (1, 5, 20, 40, 60)], flush=True)
