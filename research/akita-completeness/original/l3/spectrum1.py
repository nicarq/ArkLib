from math import isqrt, log2

from spectrum import F, M, P, averages, cos_range, entries, prices
from spectrum3 import bits, coefficient, den

assert __debug__


def term(a, b, j, w):
    return (1 + (j < M // 2)) * (
        isqrt(((a * w.denominator) << (2 * bits)) // (b * w.numerator)) + 1
    )


def norms(q):
    first = second = 0
    for j in range(40, M // 2 + 1):
        c = coefficient(*averages(entries(q, j)))
        w = 25 * ((1 - q) ** 2 + 2 * q * (1 - F(cos_range(j)[1], P)))
        assert 0 < c < den and w >= 1

        first += term(c, den, j, w)
        second += term(c * c, den * den, j, w)
    return first**2, second


if __name__ == "__main__":
    assert M == 1024 and len(prices()) == 67
    m = M << bits
    a, b = map(sum, zip(*(norms(q) for q in prices()), strict=True))
    print("single", 2 * (bits + 10) - log2(a) - 40)
    print("pair", bits + 10 - log2(b) - 20)
    assert a << (34 + 40) < m * m
    assert b << (45 + 20) < m
