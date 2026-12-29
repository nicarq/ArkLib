import sys
from fractions import Fraction as F
from math import ceil
from pathlib import Path

sys.path.append(str(Path(__file__).resolve().parents[1] / "l3"))
from certificate import P, cos_range, root_up, sin_range

assert __debug__
A = F(76, 100)
B = F(91, 100)


def modulus(xs):
    def bound(f):
        u = [f(64 * j) for j in xs]
        return max(-sum(l for l, h in u), sum(h for l, h in u))

    return F(root_up(bound(cos_range) ** 2 + bound(sin_range) ** 2), P * len(xs))


def word():
    for k in range(16):
        a = A if k else F(1)
        assert modulus([k * x for x in range(-4, 4)]) <= a
        for h in range(16):
            b = B if h else F(1)
            d = modulus([h * x for x in range(-2, 2)])
            assert d <= b
            e = modulus([k * x + h * (x < 0) for x in range(-4, 4) if x]) * F(7, 8)
            assert d * e + b / 8 <= a * b


def distance():
    p = F(31, 128)
    rho = 1 / (2**98 * p**31 * (1 - p) ** 97)
    for r in range(17, 129):
        n = 1 << (r - 1).bit_length()
        q = (1 - (1 - 2 * p) ** (128 // n)) / 2
        s = 1 - q + q / 8
        exponent = r + ceil(F(3 * 260 * r, 128))
        bound = (2**exponent * rho**43) ** 8 * s ** (7 * r * 43)
        assert bound < F(1, 2 ** (8 * 178))
    assert 43 * 7 >= 260
    assert 11 * 112 * F("1.01") <= 2**11
    assert all(
        sum((8 * (b * 256 + c - 16768) + k) % 11 == 10 for k in range(8)) <= 1
        for b in range(66, 109)
        for c in range(256)
    )


def joint():
    x = F(root_up(ceil(P**2 * A**43)), P)
    score = A**130 * (1 + 15 * x) ** 112 * (1 + 15 * B**43) ** 16
    assert score < F(12, 10**13)
    assert 1 / (1 - 4096 * score) < F("1.000000005")
    print(float(score), float(1 / (1 - 4096 * score)))
    q = 2**32 - 99
    assert (1 - F(99 * 2**21, 256 * q)) ** -256 < F("1.05")


if __name__ == "__main__":
    word()
    distance()
    joint()
