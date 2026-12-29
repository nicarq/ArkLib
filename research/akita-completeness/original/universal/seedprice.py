from fractions import Fraction as F
from math import factorial

from tilt9 import above, upperword

assert __debug__
q = 2**32 - 99
a = 224 * 1540
b = 224 * F(1029, 2)
A = a - b
W = 224 * 16206
V = F(224, 10**6)
sigma = F(96 * 217, 4 * 1000 * 10**6) / F(".88")


def check_polynomial(r, n, h, bits):
    assert n % 2 == 0 and A >= b
    absolute = (
        sum((r * W) ** i / factorial(i) for i in range(n)) + above(r * A) * (W / A) ** n
    )
    assert absolute < 2**bits

    def transform(x):
        return above(-b * x / 16) ** 16 * upperword(x) ** 32 * upperword(2 * x) ** 96

    error = above(r * A - n) * (F(n) / (h * A)) ** n * (transform(h) + transform(-h))
    assert error * 2**30 < 1
    print("word-vector price", float(r), n, bits, float(error))


def check_columns():
    assert 2 * (2 * 31 * 2 * 30) ** 2 < q
    collision = F(16**2 + 2 * sum(j * j for j in range(1, 16)), 16**4)
    assert collision == F(513, 12288)
    assert sigma < F(6, 10**6)
    cost = above(sigma * 224 * 64 * (4 + 16 + 64))
    gain = cost * (16 * collision) ** 128
    assert gain * 2**63 < 1
    for r in range(6):
        ks = [k for k in range(1024) if 512 * r <= 3 * k and 3 * k + 2 < 512 * r + 512]
        assert len(ks) >= 170
        assert len({3 * k % 512 + i for k in ks for i in range(3)}) == 3 * len(ks)
        for k in ks:
            assert all(
                65 * 128 <= i * 1024 + k - 15808 < 110 * 128 for i in range(24, 29)
            )
    assert above((224 * 192 * sigma * 1024 + V * 8 * A) / 32) ** 32 < 2**970
    assert 48 * 164 + 970 + 200 < 170 * 63
    tail = above(-2 * F((687165 - 128 * 4816) ** 2, 128 * 416 * 64**2)) ** 44
    r = 1 - F(4760, 10000)
    upper_frequency = r ** (-128) * above(F(3584, 10000 * r) - F(22500, 10000)) ** 128
    assert (tail + 64 * upper_frequency**44) * 2**2500 < 1
    assert F(48, 2**30) * (1 + F(1, 2**30)) ** 48 < F(1, 10**7)
    print("seed cancellation", 170 * 63, "bits before outer costs")


if __name__ == "__main__":
    check_polynomial(F(105, 10**6), 14, F(97, 100000), 92)
    check_polynomial(F(201, 10**6), 24, F(126, 100000), 164)
    check_columns()
