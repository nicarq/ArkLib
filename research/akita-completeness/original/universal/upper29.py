from fractions import Fraction as F

from clipped16 import clipped, eta, histogram, q

assert __debug__
costs = [
    (2047, 1, 24, 149),
    (2302, 1, 26, 252),
    (2557, 1, 28, 358),
    (2812, 1, 30, 465),
    (3067, 1, 31, 575),
    (3322, 1, 33, 685),
    (3322, 2, 21, 52),
]
assert 2047 + 5 * 255 == 3322
assert 224 * 128 + 8 * 2048 == 352 * 128
assert 352 * 128 + 4 * 8 * 256 == 416 * 128
assert 416 * 128 + 8 * 256 == 432 * 128
assert 224 // 16 == 14 and 432 // 16 == 27
assert 2 * 30**2 < q
A = q * eta**4 * F(sum((16 - abs(i)) ** 2 for i in range(-15, 16)), 16**4) ** 8


def up(x):
    return F(-(-x.numerator * 10**8 // x.denominator), 10**8)


def test(weights, n, b, j, d):
    t = F(j, 240)
    c = up(clipped(weights, t))
    e = up(A + t * t)
    assert c**n * 2 ** (4096 * b + 380) < t ** (2 * d)
    assert e**n * 2 ** (4096 * b + 760) < t ** (4 * d)
    print(n, b, j, d, float(c), float(e))


if __name__ == "__main__":
    weights = histogram()
    for row in costs:
        test(weights, *row)
    assert 32 * 3 < 2**10
