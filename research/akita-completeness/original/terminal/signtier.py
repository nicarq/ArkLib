from fractions import Fraction as F
from math import isqrt

from law import exp

assert __debug__
t = F(".03055")
damp = F(".2625")
caps = [0, 20, 48, 96, 150, 180, 212]


def root(x):
    return F(isqrt(x * 10**20 // 1) + 1, 10**10)


def upper(x):
    return exp(x, True) if x >= 0 else 1 / exp(-x, False)


def verify(h, a, b, goal, exponents):
    value = 0
    assert F(9, 4) * F(17, 256) ** 2 < F(".01")
    assert F(".0058") <= F(".19") * t
    for lo, hi, p, z in zip(
        caps[:-1], caps[1:], exponents, [0, 300, 388, 457, 502, 520], strict=True
    ):
        q = (1 + 2 * damp * hi) * b / 3
        c = a + q + 2 * root(q * a / 100)
        assert 2 * p * t * c < 1
        if lo:
            z = F(z, 100)
            assert exp(z, False) > lo
            tail = (lo - 1 - z) / 2
        else:
            tail = 0
        rate = t * (h + c) / (1 - 2 * p * t * c) - (1 - 1 / p) * tail
        value += upper(rate)
    assert value < exp(t * goal, False)
    assert F("1.01") ** 2 * root(F(212)) < exp(F("3.5"), False)
    print(h, a, float(b), goal, float(value), float(exp(t * goal, False)))


if __name__ == "__main__":
    verify(
        15, 4, F(".2"), 33, list(map(F, ["1", "1.79", "1.59", "1.37", "1.28", "1.17"]))
    )
    verify(14, 3, F(".18"), 26, list(map(F, ["1", "2.2", "1.9", "1.6", "1.5", "1.35"])))
    verify(
        13,
        F("2.5"),
        F(".15"),
        22,
        list(map(F, ["1", "2.4", "2.15", "1.9", "1.7", "1.55"])),
    )
