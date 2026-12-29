from fractions import Fraction as F
from math import comb

from retain import B
from suffix import q

assert __debug__


def p(n):
    return F(1, 2 ** min(n, 2000))


def fresh(i):
    r, b = divmod(i, 10)
    return b >= 4 and (r < 12 or r in (14, 15) or 23 <= r < 30)


def outer():
    W = {i for i in range(32, 150) if all(fresh((16 * i + j) // 8) for j in range(16))}
    assert len(W) == 45 and len(W & B) == 14
    assert len(set(range(32, 254)) - W) == 177
    assert 2 * (177 - 65 - 42) * 1024 - 32768 > 100000
    cost = 4096 + 511 + 2047 + 511 + 2044 + 120 * 128
    assert 26 * 1024 - cost == 2055
    assert 4 * (26 * 1024 - cost) - 4096 > 4000
    first = sum(fresh(j // 8) for j in range(64, 512))
    second = sum(fresh((j - 2400) // 8) for j in range(4096, 4800))
    assert first == 256 and second == 336
    assert 4 * (first * 64 - 2 * 255 - 256) - 4096 > 4000
    assert 4 * (second * 64 - 30 * 128 - 511) - 4096 > 4000
    print("B2 windows", len(W), first, second)


def dwords():
    p0 = 2 * p(256) + 127 * p(254) + comb(127, 2) * p(2 * 94)
    assert 2 * p0 < p(173)
    assert {
        8 * r + j + 240 * i for r in range(24, 29) for j in range(8) for i in range(2)
    } <= set(range(64, 512))
    assert 40 * 64 - 510 == 2050
    assert min(4 * (40 * 64 * s - 510) - 4096 * s for s in [1, 2]) >= 4104
    assert (1 + F(1, 2**24)) ** (5 * 32) - 1 < F(1, 1024)
    assert F(2**32, q) ** (2048 * 45 + 2048 + 1024 + 512) < F(101, 100)


def reductions():
    assert 17 * 20 - 2 * 147 > 2 * 20
    assert 128 - 19 == 109
    assert 15 * 128 - 511 - 39 * 32 == 161
    assert 15 * 64 - 511 - 32 == 417
    assert 2 * (3 * p(256) + p(768)) < p(253)
    assert F(101, 100) * (p(161) + 2 * p(417) + p(253)) < p(160)
    assert p(175) + p(173) + p(182) + p(159) + p(160) + p(999) < p(158)
    print("D2, B2, V2 total < 2^-158")


if __name__ == "__main__":
    outer()
    dwords()
    reductions()
