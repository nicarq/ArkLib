from fractions import Fraction as F

from band import span
from extraction import level0, q

assert __debug__


def ten():
    level0()
    assert pow(q, 32, 256) != 1
    assert pow(q, 64, 256) == 1
    for b in range(24, 29):
        t = list(range(4 + 8 * (b - 16), 13 + 8 * (b - 16)))
        assert len(span(t)) <= 211
        cells = range(1024 * b, 1024 * (b + 1))
        assert sorted({(i - 15808) // 128 for i in cells}) == t
        assert all(
            sum((8 * (256 * u + c - 16768) + k) % 11 == 10 for k in range(8)) <= 1
            for u in t
            for c in range(256)
        )
    h = 5175
    m = 256 - 211 - 8
    D = 9 * 1024 + h - 1
    r = m * 1024 - D
    assert (16 * r - 2 * m * 256) // 3 - 32768 - 65536 >= 20704
    assert (16 * m * 1024 - 2 * m * 256) // 3 - 65536 >= 130000
    assert 4 * h == 20700
    assert (2**32) ** (211 * 2048) < 2 * q ** (211 * 2048)
    assert F(2**32, q) ** (9 * 2048) < 2
    assert 64**2 * 2 < q
    assert 2 * 18 * 2 * F(1, 2**20704) + F(2, 2**524288) < F(1, 2**20697)
    assert 18 * 2 * F(1, 2**130000) + F(2, 2**20700) < F(1, 2**20697)
    assert (1280 * 32) // 2 - 20697 <= -217
    print("raw local deficit 2, common characteristic <2^-20697, TV <2^-217")


if __name__ == "__main__":
    ten()
