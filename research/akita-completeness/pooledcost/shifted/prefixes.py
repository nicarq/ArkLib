from fractions import Fraction as F
from math import comb

from rows import prefix


def population(n, width, threshold):
    row = [comb(width, i) * comb(127 - width, 31 - i) for i in range(width + 1)]
    assert sum(row) == comb(127, 31)
    a = [1] + [0] * (threshold - 1)
    for _ in range(n):
        a = [
            sum(row[i] * a[k - i] for i in range(min(k + 1, len(row))))
            for k in range(threshold)
        ]
    return F(comb(43, n) * sum(a), 2 ** (98 * n))


def match():
    fail = population(20, 30, 64)
    fail += comb(43, 20) * prefix(15) ** 20
    assert fail * 2**26 < 1
    ratio = F(31, 2 * (127 - 30 - 31 + 1))
    assert all(F(comb(97, 31 - h), comb(97, 31) * 2**h) <= ratio**h for h in range(31))
    miss = 2 * comb(43, 20) * 23 * prefix(30) ** 20 * ratio**64
    assert miss * 2**366 < 1
    assert 43 - 2 * 11 == 21
    print("individual exclusion and pair exception exponents", 26, 366)


def budget():
    delta = 5
    deleted = 18 * (3322 + 1024 * delta)
    active = 4 * 740
    sets = 4 * 12
    rank = 2 * (252 - 14 - 29)
    bits = (7350 * active - 65 * deleted) // 1000
    assert sets * 2750 == 132000
    assert (deleted, rank, bits) == (151956, 418, 11878)
    loss = F(2 ** (128 * (504 - rank)), 2**bits) * (1 + F(1, 16)) ** rank
    assert loss * 2**830 < 1
    total = sum(F(1, 2**e) for e in (383, 366, 367, 830, 630))
    assert total * 2**360 < 1
    print("erasures, rank, extracted bits, bias exponent", deleted, rank, bits, 90)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    match()
    budget()
