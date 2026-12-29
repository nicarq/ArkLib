from fractions import Fraction as F
from math import factorial

from seedprice import above, q, sigma

assert __debug__


def low_count():
    d = 65536
    earlier = 6140
    m = 17152
    u = 128
    assert d + earlier + m == 88828
    assert d + m == 82688
    assert 4 * 511 + 255 + 34 * 128 - 511 == earlier
    assert (u - 65) * 2048 - d - 2 * earlier >= 2 * m
    assert 8 * (u - 65) * 86 - ((d + 2 * earlier) * 86 // 256) >= m
    bound = (
        1
        + sum(4 * q ** (2 * t) for t in range(1, 86))
        + sum(8 * q ** (2 * t - 64) for t in range(86, 128))
    )
    assert bound**2 < 2**12170
    assert m - (2 * 2048 + 511 + 1 + 2047) == 10497
    assert q**1022 * (F(1, 2**42000) + 2 * F(1, 2 ** (4 * 10497))) < F(1, 2**9275)
    assert 21500 - 12170 == 9330
    assert sum(4 * q ** (2 * t) for t in range(230)) < 2**14660


def trig():
    def cos(x, n):
        return sum((-1) ** k * x ** (2 * k) / factorial(2 * k) for k in range(n + 1))

    lo = F(31415926, 10**7)
    hi = F(31415927, 10**7)
    c = [(lo * m / 16, cos(hi * m / 32, 7)) for m in range(1, 16, 2)]
    assert all(d > 0 for _, d in c)
    n = 128
    total = F(0)
    for i in range(n):
        x = F(i, 2 * n)
        h = sum(cos(y * x, 6) / d for y, d in c) / 8
        total += h * h * (F(1, n) + F(2, q))
    assert total < F("4.8")
    print("mean square Lebesgue envelope", float(total))


def addresses():
    for i in range(6):
        selected = [
            k for k in range(1024) if i * 512 <= 3 * k and 3 * k + 2 < (i + 1) * 512
        ]
        assert len(selected) >= 170
        for k in selected:
            avoid = []
            for d in range(24, 29):
                a = 1024 * d + k - 15808
                assert 66 * 128 <= a < 109 * 128
                u = a - 128 * (55 if a < 82 * 128 else 82)
                assert 0 <= u < 2 * 1792
                avoid.append(u // 512)
            assert max(avoid.count(x) for x in range(8)) <= 2


def prices():
    col = F(513, 12288)
    assert col > F(1, 24)
    scale = above(sigma * 224 * 64 * 84)
    assert scale * (F("4.8") ** 2 * col / 16) ** 64 < F(1, 2**249)
    assert (16 * 24) ** 8 <= 2 ** (6 * 12)
    assert F(16 * 24, 1) <= 2**9
    n = 43 * 2048
    assert F(2**32 + 99 * 2**12, q) ** n < 2**14
    assert 249 * 170 - 14 - 12170 - 14660 > 14000
    assert 9275 - 970 - 164 * 48 > 420


if __name__ == "__main__":
    low_count()
    trig()
    addresses()
    prices()
