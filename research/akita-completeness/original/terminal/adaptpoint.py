from fractions import Fraction as F

from e4 import bigexp, explow
from law import rr
from pairpoint import two
from principal import norm2
from projection import lg

assert __debug__

T = F(21, 4) / (F("7.72715") * 10**6)
C = F("7.8315625")
NU = T * F("1.05") ** 2 * 112 * F(85, 4)
CENTER = T * C**2 * norm2()[1]
ALPHA = F(19, 20)
S = F("5.91") / 10**6


def moment(n, s, p, b, spend=None):
    grid = 128 * n * (rr - 1)
    den = 1 - 2 * p * NU / ALPHA
    assert den > 0
    slope = 2 * b * b * NU / (ALPHA * den)
    if spend is not None:
        assert slope < spend
        slope = slope * spend / (spend - slope)
    x = 2 * s * F("42.5") / (1 - ALPHA)
    assert x < 1
    energy = 8 * n * 416 * s * s * F("378.25") / (2 * (1 - ALPHA) * (1 - x / 3))
    return grid + energy + 8 * n * (ALPHA * lg(1 / den) + slope * CENTER)


def row(n, d, h, theta, millis, coefficient):
    price = F(2 * h * h, theta)
    main = moment(n, h * S, h, h, price)
    squared = moment(n, 2 * h * S, 2 * h + theta, 2 * h)
    delta = two(8 + 19 * (d - 7))
    bound = bigexp(main) + delta * bigexp(squared / 2)
    logbound = F(millis, 1000)
    assert bound < explow(h * logbound)
    assert price / h <= F(coefficient, 100000)
    print(n, d, h, theta, float(logbound), float(price / h))


if __name__ == "__main__":
    assert sum((F(i) + F(1, 2)) ** 2 for i in range(-8, 8)) / 16 == F(85, 4)
    assert sum((F(i * i) - F("21.5")) ** 2 for i in range(-8, 8)) / 16 == F("378.25")
    for terms in [
        (1, 7, 1, 40, 42, 5000),
        (1, 7, 5, 80, 60, 12500),
        (1, 7, 12, 84, 102, 28572),
        (1, 10, 1, 128, 36, 1563),
        (1, 10, 3, 124, 47, 4839),
        (1, 10, 5, 123, 59, 8131),
        (1, 10, 8, 114, 76, 14036),
        (1, 10, 10, 110, 88, 18182),
        (1, 10, 12, 106, 100, 22642),
        (1, 10, 15, 100, 117, 30000),
        (1, 10, 20, 90, 146, 44445),
        (1, 10, 25, 80, 176, 62500),
        (1, 10, 30, 70, 205, 85715),
        (1, 10, 35, 60, 235, 116667),
        (1, 10, 40, 50, 264, 160000),
        (5, 10, 1, 160, 175, 1250),
        (5, 10, 3, 160, 239, 3750),
        (11, 10, 1, 120, 378, 1667),
        (11, 10, 2, 120, 441, 3334),
        (11, 10, 3, 119, 504, 5043),
        (12, 9, 1, 105, 410, 1905),
        (13, 8, 1, 59, 440, 3390),
        (5, 7, 1, 28, 201, 7143),
        (5, 7, 2, 36, 227, 11112),
        (11, 7, 1, 15, 412, 13334),
    ]:
        row(*terms)
