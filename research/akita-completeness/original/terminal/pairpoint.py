from functools import cache
from math import ceil, comb, log2

from law import F, Q, exp, sqrt_up

assert __debug__

LANES = 30 * 32
RATIO = F(Q - 1, Q - 2) ** 10
GRID = 2**1510


def two(n):
    return F(1, 2**n)


def upper(x):
    return F(ceil(x * GRID), GRID)


@cache
def single(d, k):
    if not k:
        return F(1)
    if not d:
        return two(16 * k)
    val = single(d - 1, 2 * k)
    if k >= 2:
        val += comb(k, 2) * two(127) * single(d - 1, k - 1)
    return upper(val)


@cache
def both(d, k):
    if not k:
        return F(1)
    if not d:
        assert k <= 1024
        return two(16 * k) * (1 + two(220))
    val = both(d - 1, 2 * k)
    if k >= 2:
        v = both(d - 1, k - 1)
        a = (two(16) + F(1, Q - 1)) ** 2 * v
        fourth = sum(
            comb(4, i) * single(d - 1, i) * two(126 * (4 - i)) for i in range(5)
        )
        b = sqrt_up(2 * fourth * both(d - 1, 2 * (k - 1)))
        val += comb(k, 2) * (two(255) * v + two(127) * min(a, b))
    return upper(val)


def bits(x):
    return log2(x.denominator) - log2(x.numerator)


def compare(d):
    excluded = 2 * LANES * 2**12 * (Q - 1) * RATIO * single(d - 1, 1)
    energy = LANES * (Q - 1) ** 2 * RATIO**2 * (both(d, 1) + LANES * single(d, 1) ** 2)
    failure = 2 * sqrt_up(energy) * 64**2
    print(
        d, "endpoint", bits(excluded), "energy", bits(energy), "failure", bits(failure)
    )
    return excluded, failure


def controls():
    c = F(Q, (Q - 1) ** 2)
    assert c < two(127) and c**2 < two(255)
    assert F(1, Q) + F(1, Q - 1) < two(126)
    excess = F(2**16, (Q - 1) ** 2)
    assert 1024 * excess / (1 - 1024 * excess) < two(220)
    assert (1 + two(12)) ** LANES < F(13, 10)
    assert exp(F(1), True) < 3
    assert 4 * (1 - 2 * LANES * two(24)) > F(13, 10) ** 2
    for k in range(7):
        start = 64 + 128 * k
        assert start + 128 <= 1024
        for b in range(10):
            for v in range(2):
                active = [i for i in range(start, start + 128) if i >> b & 1 == v]
                assert len(active) in (0, 64, 128)
    for j in range(4, 110):
        offset = (15808 + 128 * j) % 1024
        assert offset == 960 or offset == 64 + 128 * ((j - 5) % 8)
    for d in range(6, 11):
        a, b = compare(d)
        assert a < two([104, 167, 231, 294, 358][d - 6])
        assert b < two([105, 153, 192, 232, 272][d - 6])
        if d >= 7:
            assert a + 8 * b < two(150)
    envelope = (
        two(167) + 8 * two(153) + F(20, Q) * (two(104) + 8 * two(105)) + F(180, Q**2)
    )
    assert F("1.05") * F("1.01") ** 6 * envelope < two(149)


def exceptions(d, scores):
    a, b = compare(d)
    oa, ob = compare(d - 1)
    e = 8 + 19 * (d - 7)
    return (
        a
        + scores * b * 2 ** (2 * e - 12)
        + F(20, Q) * (oa + scores * ob * 2 ** (2 * e - 12))
        + F(180, Q**2)
    )


if __name__ == "__main__":
    controls()
    for d, budget in [(7, 145), (8, 146), (9, 148), (10, 149)]:
        assert F("1.05") * F("1.01") ** 6 * exceptions(d, 4) < two(budget)
