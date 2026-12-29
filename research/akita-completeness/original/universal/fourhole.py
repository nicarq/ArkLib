from fractions import Fraction as F
from math import comb

from hole import c
from suffix import window

assert __debug__


def p(e):
    return F(1, 1 << e)


def verify():
    assert 2 * (8 * (768 - 44) - 511) - 32 * 9 > 10000
    assert 2 * 1024 * 2048 * 99 < 2**32
    for j in range(32, 128):
        s = 8 * (256 * 109 - 16768)
        assert (
            s <= ((s + 8 * j) // 11) * 11
            and ((s + 8 * j + 7) // 11 + 1) * 11 <= 8 * 11264
        )
    assert len(window(65)) - 66 >= 31
    assert min(len(window(t)) for t in range(67, 109)) - 109 >= 31
    m = 31
    assert 6 * (1024 * m - 2044) - 256 * m - (512 * m + 2) // 3 - 32768 * 5 > 1000
    C = set(range(32, 254)) - set(range(129, 141)) - {218, 219}
    assert len(C) == 208
    for t in range(66, 70):
        assert C.isdisjoint({2 * t, 2 * t + 1})
    assert (
        max(
            sum((8 * (256 * t - 16768 + x) + j) % 11 == 10 for x in C)
            for j in range(8)
            for t in range(66, 109)
        )
        <= 20
    )
    for t in range(66, 109):
        s = 8 * (256 * t - 16768)
        for j in C:
            assert (
                s <= ((s + 8 * j) // 11) * 11
                and ((s + 8 * j + 7) // 11 + 1) * 11 <= s + 2048
            )
    assert len(C) - 4 * 11 - 2 * 8 == 148
    assert comb(128, 31) >= 2**98
    total = 0
    for r in range(1, 2049):
        p0 = 98 if r < 512 else 109
        R = (148 - p0) * r - (2044 * r // 256 if r < 128 else 2044)
        if r <= 3:
            print("R", r, R)
            if r == 1:
                cost = 2**32 * c(384) ** R
                cost += 2 * sum(
                    min(1, F(12 * comb(16, s) * comb(8 * s, 31), 2**98))
                    * c(12 * s) ** R
                    for s in range(4, 17)
                )
            else:
                cost = 4 * 2 ** (32 * (2 * r - 1)) * c(24) ** R
        elif r < 9:
            cost = 4 * 2 ** (32 * (2 * r - 1)) * c(12) ** R
        else:
            v = max(2 * R, (8 * R - 40 * r) // 3) - 32 * (2 * r - 1)
            cost = (4 if r < 512 else 48) * p(min(v, 1000))
        if r < 9:
            print(
                "price", r, cost.denominator.bit_length() - cost.numerator.bit_length()
            )
        total += cost
    print("sum", total.denominator.bit_length() - total.numerator.bit_length())
    assert 2 * 4096 * total + 176 * p(1000) + 1024 * p(10000) + p(606) < p(200)


if __name__ == "__main__":
    verify()
