from decimal import ROUND_CEILING, getcontext
from decimal import Decimal as D
from fractions import Fraction as F
from functools import cache
from math import ceil, factorial

getcontext().prec = 32
getcontext().rounding = ROUND_CEILING
assert __debug__

P = 10**48


@cache
def coeff(i):
    x = F(i * i, 16)
    z = F(1)
    t = F(1)
    for j in range(1, i + 32):
        t *= x / (j * j)
        z += t
    z += t
    mult = F(factorial(i), i**i) * F((D(i) / 2).exp().next_plus()) * z
    return ceil(mult * P)


def num(t, s, l, x, n):
    def f():
        y = 0.525 / n**2
        d = e = 1
        m = 1
        j = 1
        for r in range(200):
            a = ((x + l) * r + (t + s) / 2) * d * y - x * l * (
                r - 1 + t / (2 * l)
            ) * r * e * y * y
            e, d = d, a
            if d < m:
                m = d
                j = r + 1
            if d > 3 * m:
                break
        return j

    p = f()
    u = v = 1
    for i in range(p):
        w = (2 * (x + l) * i + t + s) * u - 2 * x * (2 * l * (i - 1) + t) * i * v
        v, u = u, w
    return D(u * coeff(p) * 21**p) / ((80 * n * n) ** p * P)
