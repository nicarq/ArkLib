from fractions import Fraction as F
from math import comb

from extraction import q
from suffix import checkwindows, window

assert __debug__


def c(n):
    a = [1]
    for _ in range(n):
        a = [sum(a[max(0, i - 3) : i + 1]) for i in range(len(a) + 3)]
    assert max(a) == a[3 * n // 2]
    return F(max(a), 4**n)


def verify():
    checkwindows()

    def p(i):
        return F(1, 2**i)

    for g in range(1024):
        z = {16768 + 11 * g + j for j in range(11)}
        lost = {i % 256 for i in z} | {2 * (i // 256) + k for i in z for k in (0, 1)}
        assert len(lost) <= 15
    assert len(window(66)) - 30 == 178
    assert (
        max(
            sum((8 * (256 * 66 - 16768 + j) + h) % 11 == 10 for j in window(66))
            for h in range(8)
        )
        == 19
    )
    assert 2 * (8 * (768 - 22) - 511) - 32 * 9 > 10600
    assert (16 * (26 * 1024 - 2044) - 2 * 26 * 256) // 3 - 32768 * 3 >= 28000
    assert comb(128, 31) >= 2**98
    assert 1024 * 2048 * 2 * 99 < 2**32
    high = F()
    for r in range(2, 2049):
        R = 69 * r - (2044 * r // 256 if r < 128 else 2044)
        bits = max(2 * R, (8 * R - 2 * 19 * r) // 3) - 32 * (2 * r - 1)
        assert bits >= 206
        high += 4 * p(min(bits, 1000))
    R = 69 - 2044 // 256
    assert R == 62
    low = (q - 1) * c(32) ** R
    endpoint = 2 * sum(
        min(F(1), F(comb(16, s) * comb(8 * s, 31), 2**98)) * c(2 * (s // 2)) ** R
        for s in range(4, 17)
    )
    for term in [high, low, endpoint]:
        print(
            "bits before union",
            term.denominator.bit_length() - term.numerator.bit_length(),
        )
    assert 2 * 4096 * (high + low + endpoint) + 512 * p(10600) + 176 * p(28000) + p(
        606
    ) < p(187)


if __name__ == "__main__":
    verify()
