from fractions import Fraction as F
from math import comb

p = 2**32 - 99
eta = F(2**32, p)


def fee(k, r, b):
    assert 2 * k <= r
    x = F(comb(r, k), b ** (r - k))
    assert x * 2**160 < 1
    return x


assert 40 * 64 - 1355 == 1205 > 2 * 513
assert 40 * 128 - 1355 == 3765 > 2 * 645
assert 2 * 380 < 1356
base = fee(255, 645, 4) + fee(127, 380, 4) + 2 * fee(63, 136, 16)
prefix = base + 2 * fee(127, 254, 16) + fee(191, 513, 4)
binary = fee(255, 1356, 2) + 2 * fee(127, 380, 4)
assert (eta ** (96 * 128) * (base + 3 * prefix) + eta**512 * binary) * 2**155 < 1
