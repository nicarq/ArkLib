from fractions import Fraction
from itertools import product
from math import comb

from weighted40 import moments

assert __debug__

ROWS = (
    (48, 108, 9),
    (56, 109, 49),
    (64, 111, 88),
    (72, 112, 126),
    (80, 113, 164),
    (88, 115, 201),
    (96, 116, 237),
    (104, 118, 272),
    (112, 119, 307),
    (120, 120, 341),
    (128, 122, 375),
    (136, 123, 408),
    (144, 125, 441),
    (152, 126, 473),
    (160, 127, 505),
    (168, 129, 537),
)


def prefix(n, q, d, same):
    return sum(
        (-1) ** (r - i) * (q - 1) ** i * comb(same, i) * comb(n - same, r - i)
        for r in range(d + 1)
        for i in range(r + 1)
    )


def weights():
    a = moments(2, 19200, 60, 25, ROWS[-1][0] // 2)
    assert a[1] == 53721139200
    threshold = 4 * 512 * 485000000
    for d, h, b in ROWS:
        assert d % 4 == 0
        c = h * a[1] // 100
        m = sum(comb(d, i) * (-c) ** (d - i) * a[i] for i in range(d + 1))
        assert m > 0 and c < threshold
        assert m << (272 + b) <= (threshold - c) ** d < m << (273 + b)
        print(d, h, "cost exponent", b - 14)
    assert Fraction(975, 1000) + Fraction(1, 128) <= Fraction(988, 1000)


def verify():
    for n, q in ((3, 3), (4, 2)):
        for d in range(n + 1):
            x = list(product(range(q), repeat=n))
            row = [prefix(n, q, d, t.count(0)) for t in x]
            assert sum(row) == len(x)
            assert sum(a * a for a in row) == len(x) * row[0]
            for k in range(d + 1):
                for pattern in product(range(q), repeat=k):
                    assert sum(
                        a for t, a in zip(x, row, strict=True) if t[:k] == pattern
                    ) == len(x) * (not any(pattern))
    weights()


if __name__ == "__main__":
    verify()
