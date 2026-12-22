from collections import Counter
from fractions import Fraction as F
from math import comb, factorial, ceil, isqrt

from cells import BOUNDS

TRANSFER = F(1000421, 10**6)
PPQ = 10**15


def energy():
    bits = [1]
    for j in range(128):
        atom = Counter((2 - (j % 4 == 0)) * d * d for d in range(-8, 8))
        row = [0] * (len(bits) + max(atom))
        for k, w in atom.items():
            for i, a in enumerate(bits):
                row[i + k] += w * a
        bits = row
    assert len(bits) == 14337 and sum(bits) == 16**128
    return F(sum(bits[8201:]), 16**128)


def spectral():
    scale = F(352, 7)
    a = 28 / scale

    def coeff(k, x):
        return sum(
            F(factorial(2 * k) * comb(2 * k, j), factorial(k) * factorial(j)) * x**j
            for j in range(2 * k + 1)
        )

    central = [coeff(k, 0) for k in range(23)]
    counts = [1] + [0] * 22
    for _ in range(63):
        counts = [
            sum(counts[i] * central[k - i] for i in range(k + 1)) for k in range(23)
        ]
    total = sum(counts[k] * coeff(22 - k, a) for k in range(23))
    return factorial(22) * total * (16 * scale / 38000) ** 44


def calculate():
    a, b = energy(), spectral()
    assert F(201, 200) * a <= F(343, 10**18)
    assert F(201, 200) * b <= F(451, 10**18)
    p = a + b
    x = F(isqrt(ceil(2**160 * p)) + 1, 2**80)
    assert p <= x * x
    print("one-grid joint union, scale 10^21", ceil(p * 10**21))
    for h, n in BOUNDS.items():
        risk = TRANSFER * 4096 * (p + x / 2**n)
        print("slots, bits, selected union over 4096 in 10^-15", h, n, ceil(risk * PPQ))
        if h >= 36:
            assert risk < F(5, 10**12)
    for live in (1008, 1012, 1016, 1024):
        count = 44 - (1024 - live)
        assert count in BOUNDS
        print("active rows, least slots, error exponent", live, count, BOUNDS[count])


if __name__ == "__main__":
    calculate()
