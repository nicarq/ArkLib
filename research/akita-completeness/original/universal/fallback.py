from fractions import Fraction

from reach import UNIT, U

assert __debug__


def price(base, weight, rate):
    return max(
        100 * U[(base + d + 49) // 50] - rate * weight * max(0, d - 9632) ** 2
        for d in range(28673)
    )


def line(e, amount, n, rate):
    a, b, c = [
        price(e + 28672 + opening, weight, rate)
        for opening, weight in [(14336, 60), (0, 60), (0, 25)]
    ]
    assert a >= b
    upper = Fraction(n * a + (240 - n) * b + 272 * c, 512 * 100 * UNIT) + Fraction(
        rate * amount, 10**8
    )
    assert upper <= Fraction(39, 40)
    return float(upper)


for e, n, rate, n2, rate2 in [
    (2224, 240, 93, 240, 78),
    (3224, 211, 97, 193, 84),
    (4256, 169, 98, 153, 85),
    (5224, 136, 104, 121, 97),
    (6224, 107, 113, 95, 95),
    (7224, 83, 115, 72, 102),
    (8224, 62, 123, 53, 102),
    (9224, 45, 118, 36, 110),
    (10224, 29, 127, 22, 110),
    (11224, 16, 122, 10, 108),
    (12224, 4, 125, 0, 103),
]:
    print(e, n, line(e, 234740, n, rate), n2, line(e, 306475, n2, rate2))
