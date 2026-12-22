from fractions import Fraction as F
from math import comb

from multipliers import FIELD, Q


def observations():
    pres = 1408
    s = 2 * (1408 - 96) - 2048 - 10
    d = 2047 + 511
    h = 600
    assert pres * 8 == 11264
    assert 4 * s == 2264 and 8 * s - d > 2 * h and 8 * s - d - h > h
    k = F(2**512, 4 ** (4 * s))
    total = 4 * F(2**512, 4**h) + 4 * 4 ** (d + h) * k**2 / (1 - k)
    assert total * 2**680 < 1
    print(
        "free rank, rank-one and remaining rank-two ceilings, failure exponent",
        s,
        h,
        8 * s - d - h,
        680,
    )
    adaptive = 2 * (255 + 127)
    fixed = 4 * 2048 + 1024 + d
    assert fixed == 11774 and adaptive == 764
    pre = fixed + pres * 8
    tax = 2 * adaptive + 1
    assert 264 * 12 * 16 - 2 * pre - 3 * tax == 25
    assert 132 * 12 * 16 > 2 * (fixed + adaptive)
    assert 140 * 12 * 15 > 2 * (fixed + adaptive + 8)
    assert 235 * 30 * 16 > 2 * 55 * 1024
    print(
        "first-list ceiling, chain ceiling, band penalty, guaranteed spare",
        pre,
        adaptive,
        tax,
        25,
    )


def indices():
    for i in range(1024):
        for a in range(88):
            raw = i * 88 + a
            s = i % 128
            group, l = divmod(a, 11)
            j = 88 * s + group * 11 + l
            assert j == raw % (128 * 88)
            assert j // 8 == 11 * s + a // 8
            for y in (0, 15):
                k = 256 * (8 * i + group) + 16 * y
                assert k + 15 < 1024 * 2048
    for a in range(110):
        u = set()
        for k in range(16):
            v = {a * 512 + 128 * t + 16 * m + k for t in range(4) for m in range(8)}
            assert len(v) == 32 and u.isdisjoint(v)
            u |= v
        assert u == set(range(a * 512, (a + 1) * 512))
    print("projection chunk and opening maps checked")


def smoothing():
    a = F(19, 200)
    mean = sum(comb(16, j) * comb(2 * j, j) * (-a / 4) ** j for j in range(17))
    assert mean**1000 * 2**917 < 1
    assert (1 - a) ** (10 * 264) * 2**381 >= 1
    error = 3 * 192 * Q**3 * FIELD**8 * mean**1850 * 2**381
    assert error * 2**185 < 1
    print("one special-frequency error below 2^-185")
    tiny = F(480, Q**16)
    assert tiny * 2**502 < 1
    for e in [94, 98, 109, 110]:
        z = tiny + F(3, 2**e) + error
        assert z * 2 ** (e - 2) < 1
        print("gamma exponent and guaranteed absolute bias exponent", e, e - 2)


if __name__ == "__main__":
    observations()
    indices()
    smoothing()
