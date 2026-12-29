from fractions import Fraction as Q

from adapt import grade
from first import rr
from law import Q as size
from law import rec
from maskgrade import grades, six

assert __debug__

bills = [
    [
        (26, 68, 153),
        (45, 65, 138),
        (60, 62, 125),
        (80, 56, 106),
        (100, 50, 89),
        (120, 47, 74),
        (150, 41, 54),
    ],
    [
        (5, 40, 145),
        (12, 36, 143),
        (26, 36, 139),
        (45, 32, 132),
        (80, 20, 121),
        (150, 8, 109),
    ],
]
limits = [7800, 7700]


def rate(i, b, u):
    g, h = grades[b], six[b]
    return grade(
        limits[i],
        g[2] if i else h[2],
        g[-2] if i else (g[-2], h[-2]),
        [11, 8, 15, 14, 10, 16, 13],
        Q(u, 100),
        bad=bool(i),
        alpha=Q(0),
        grid=[limits[i]],
        mu=g[-1] if i else (g[-1], h[-1]),
        tight=True,
    )


def verify():
    def bit(k):
        return Q(1, 2**k)

    fee = (size - 1) * Q(size - 1, size - 2) ** 10 * rec((1,) * 32, 1, 16)
    assert (20 + 12 * 8 * 36 + 2 * 16 * 81) / Q(size) + fee * 2**9 < bit(114)
    assert (1 + bit(24)) ** 192 * (1 + bit(9)) ** 32 * rr**896 < Q(11, 10)
    assert Q(11, 10) < Q(101, 100) ** 20
    for row, a, d in ((23, 960, 64), (24, 448, 64), (29, 128, 32)):
        for k in range(a, a + d):
            assert 320 <= 3 * k % 512 <= 509
            assert 24128 <= row * 1024 + k < 29888
    for i, schedule in enumerate(bills):
        cost = Q(0)
        prev = 0
        for b, u, e in schedule:
            assert b > prev
            cost += min(1, (4 if i else 12) * bit(prev)) * bit(e)
            prev = b
        assert cost + (4 if i else 12) * bit(prev) < bit(144)
        print("charged in units of 2^-144", float(cost * 2**144))
    assert 2 * Q(102, 100) * Q(101, 100) ** 4 * Q(1001, 1000) ** 2 * Q(103, 100) < 4


if __name__ == "__main__":
    verify()
    for i, schedule in enumerate(bills):
        for b, u, e in schedule:
            v = rate(i, b, u)
            assert v >= e, (i, b, float(v), e)
