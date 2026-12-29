from fractions import Fraction as F
from math import comb, factorial

from cellcaps import MIDDLE

assert __debug__
q = 2**32 - 99
rho = F(2**32, q)
assert comb(64, 31) * comb(32, 10) < 2**87
mass = F(comb(63, 31) * comb(31, 10), 2**87)
assert mass > F(262, 1000)
assert 11 * 256 == 2048 + 768
assert (128 * 2048 + 11 * 256 + 11 * 2048 + 7 * 11 * 256) // 2048 == 150
assert (2**31 + 4 * (8**10 - 1) // 7) // 8**10 == 2


def conv(x, y):
    return [
        sum(comb(k, j) * x[j] * y[k - j] for j in range(k + 1)) for k in range(len(x))
    ]


def power(x, m):
    z = [1] + [0] * (len(x) - 1)
    for _ in range(m):
        z = conv(z, x)
    return z


def root(x, n):
    a, b = 0, 1
    while b**n < x * 10 ** (6 * n):
        b *= 2
    while b - a > 1:
        c = (a + b) // 2
        if c**n >= x * 10 ** (6 * n):
            b = c
        else:
            a = c
    return F(b, 10**6)


def estimate(k):
    moment = lambda w: [
        sum((w * i * i) ** j for i in range(-4, 4)) for j in range(k + 1)
    ]
    avg = conv(power(moment(1), 8), power(moment(2), 24))[-1]
    avg = F(avg, 8**32 * 56**k) * rho**32
    sign = sum(comb(31, j) * (31 - 2 * j) ** (2 * k) for j in range(32))
    scale = root(F(sign, 2**31) * avg, 2 * k)
    return 224**2 * root(factorial(k), k) * (F(1, 2) + scale / 16) ** 2


for k, bound in zip((4, 6, 8, 10, 12, 14, 16, 20), (*MIDDLE, 5497)):
    value = estimate(k)
    print(k, int(value) + 1)
    assert value <= 1000 * bound
