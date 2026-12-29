from fractions import Fraction as F
from math import ceil, factorial

from seedprice import sigma
from tilt9 import above, upperword

assert __debug__
n = 118
r = F(201, 10**6)
B = 48 * 115248
W = 48 * 224 * 16206
M = 550000
h = F(405, 10**6)


def up(x):
    return F(ceil(x * 10**21), 10**21)


def moment(t):
    return (
        up(above(-t * B / 1536) * up(upperword(t)) * up(upperword(2 * t)) ** 3) ** 1536
    )


def check():
    t = F(n, M * h)
    err = (moment(h) + moment(-h)) * (t * above(F(-1))) ** n
    assert err * 2**190 < 1
    assert err * above(r * M) * 2**32 < 1
    assert (
        sum((r * W) ** k / factorial(k) for k in range(n)) + above(r * M) * F(W, M) ** n
        < 2**1141
    )
    assert F(W, M) ** n < 2**981
    assert (
        above(
            sigma * 1024 * (224 * 192 - 9632)
            + F(224, 10**6) * 8 * (224 * 1540 - 115248)
        )
        < 2**887
    )
    assert 1141 + 887 + 50 < 2100
    assert (
        2**180 * (F(2**32, 2**32 - 99) ** (48 * 128) * err + F(1, 2 ** (2100 - 981)))
        < 1
    )
    print("total centered Z", B, M)


if __name__ == "__main__":
    check()
