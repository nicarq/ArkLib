from fractions import Fraction as F
from math import comb

p = 2**32 - 99
eta = F(2**32, p)


def fee(k, r, b):
    assert 2 * k <= r
    result = F(comb(r, k), b ** (r - k))
    assert result * 2**160 < 1
    return result


assert 2 * 645 <= 40 * 64
assert 645 <= 16 * 64
outer = fee(255, 645, 4) + fee(127, 380, 4) + 2 * fee(63, 136, 16)
binary = fee(255, 1356, 2) + 2 * fee(127, 380, 4)
total = eta ** (96 * 128) * outer + eta**512 * binary
assert total * 2**157 < 1
assert F(948, 1000) + total * 2**133 < 1
