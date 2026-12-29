from fractions import Fraction as F
from math import comb

from tilt9 import B, above, eta, logcell, r

assert __debug__
a = 2558 + 3 * 511 + 255 + 34 * 128
h = 34 * 64


def rank(p, n, d):
    return n * p - (
        n * d // 128 if n < 64 else n * (d - h) // 128 + h if n < 128 else d
    )


def price(p, n, m):
    R = rank(p, n, a) - m
    return max(2 * R, (8 * R - 44 * n) // 3) - 32 * (2 * n - 1)


def common():
    assert a == 8698
    assert min(price(101, n, 300) for n in range(1024, 2049)) >= 20000
    n = rank(144, 1, a)
    assert n == 77
    bad = F(comb(8, 2) * comb(38, 31), 2**98)
    one = 4 * (2**32 * F(33, 256) ** n + bad * F(1, 2 ** price(144, 1, 0)))
    assert one < F(1, 2**190)
    assert min(price(144, n, 0) for n in range(2, 1024)) >= 270
    assert rank(8 * (136 - 67), 1, a) >= 300
    assert min(price(144, n, 300) for n in range(40, 1024)) >= 2000
    error = 2**16 * one + 2**50 * (F(1, 2**270) + F(2**64, 2**2000)) + F(1, 2**300)
    assert error < F(1, 2**170)
    print("Joint prior", float(error * 2**170))


def late():
    tiny = 4 * (300 - 39) - 128
    larger = min(4 * rank(208, n, a + 2047) - 128 * n for n in range(2, 257))
    print("Late tests", tiny, larger)
    assert min(tiny, larger) >= 740
    assert 256 * 2 * 16 * 2**722 < 2**740


def weights():
    v = 8 * logcell(r, True) - r * B
    cap = r * 640000
    prior = eta**1024 * (1 + F(1, 2**39)) * above((v - cap) / 8) ** 8
    assert prior < F(1, 2**200)
    response = F(".096") * F("54.25") / 10**6 / F(".88") * 1024 * (224 * 192 - 9632)
    assert above(cap + response) < 2**499
    assert 1141 + 499 + 179 - 2100 <= -280
    assert 499 + 179 - 722 <= -44
    print("V cap", float(prior * 2**200))


if __name__ == "__main__":
    common()
    late()
    weights()
