from fractions import Fraction as F
from functools import lru_cache
from math import comb

assert __debug__


def p(n):
    return F(1, 2**n)


def moment(n, k, t, r=1):
    return F(comb(n, t), comb(k, t)) * p(r * t)


def initial():
    a = (p(128) + moment(127, 82, 38)) ** 32
    b = 32 * (p(128) + moment(81, 33, 17, 2)) ** 31
    c = 32 * 31 * moment(222, 133, 45) ** 30
    assert all(moment(n, n - 89, 45) <= moment(222, 133, 45) for n in range(222, 255))
    assert a + b + c < p(183)
    print("three-cell exception < 2^-183 before densities")


@lru_cache(None)
def certified(n, budget, cap, d, miss):
    if 128 * n - 2 * min(budget, n * cap) - 32 * d + 128 * miss >= 180:
        return True
    if n == 0:
        return False
    for e in range(min(cap, budget) + 1):
        if not certified(n - 1, budget - e, e, min(d, 4 * (d + e) // 5), miss):
            return False
        if not miss and not certified(n - 1, budget - e, e, d, 1):
            return False
    return True


def verify():
    assert 2 * 255 + 1 - (2 * 128 + 90) == 165
    assert certified(29, 165, 128, 512, 0)
    assert 2 * ((1 + 29 * 4) * p(180) + comb(29, 2) * 16 * p(256)) + 2 * p(183) + p(
        176
    ) < p(172)
    print("conditional count and three-cell price < 2^-172")


if __name__ == "__main__":
    initial()
    verify()
