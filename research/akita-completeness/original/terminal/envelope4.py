from math import comb

from e4 import bigexp

from terminal import F, Q, explow

assert __debug__


def verify():
    assert comb(126, 31) < 2**98 < comb(126, 31) + comb(123, 30)
    assert 126 < 123 * (1 + F(1, 3)) ** 3
    assert 1 / (4 * (1 - F(1, 3) ** 2)) + F(2, 1230) < F(".283")
    assert bigexp(F(5, 2)) < 13 * Q
    r = F(1, 138)
    assert F(Q, explow(F(31415, 10000) ** 2 / 2)) < r
    assert F(Q, explow(F(31415, 10000) ** 2 / 4)) < F(1, 10)
    assert (1 - 2 * r / (1 - r)) ** 2 - 3 * F(Q, explow(36)) > F(Q, explow(F(".031")))
    assert 2 * F(110, 10**9) * 23000000 * 372 < 46**2


if __name__ == "__main__":
    verify()
