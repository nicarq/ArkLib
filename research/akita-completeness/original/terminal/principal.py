from fractions import Fraction as F

from linear4 import P, cos_range

assert __debug__


def norm2():
    m = [1] * 16 + [2] * 48 + [1] * 16
    c = [sum(x * y for x, y in zip(m, m[k:], strict=False)) for k in range(len(m))]
    return [
        F(c[0], 4)
        + sum(F(w * cos_range(4 * k)[side], 2 * P) for k, w in enumerate(c[1:], 1))
        for side in range(2)
    ]


def verify():
    beta = F(5, 8)
    o, b = F("1.05"), F(".53")
    d2 = 6 * beta**2 + o**2 + 4 + b**2
    assert d2 == F("7.72715")
    t = F(21, 4) / (10**6 * d2)
    C = 4 + 4 * beta + o + b * 272 / 512
    c = [4 + 4 * beta + o + b * (j < 272) - 2 * beta * F(17, 256) for j in range(512)]
    assert C == F("7.8315625")
    ratio = C / c[0]
    assert F(".97931351142763") < ratio < F(".97931351142764")
    price = 2 * C * sum(c) - 512 * C * C
    shift = 3 * F(3, 2) * 6 * beta**2 / d2
    for modulus in norm2():
        base = t * price * modulus
        fixed = base - shift - F(348, 5)
        var = t * modulus * sum((cj - C) ** 2 for cj in c)
        print("base", float(base), "fixed", float(fixed), "constant square", float(var))
        assert F("66.69931182567") < base < F("66.69931182568")
        assert F("-4.265600") < fixed < F("-4.265599")
        assert 0 < var < F(".1")


if __name__ == "__main__":
    verify()
