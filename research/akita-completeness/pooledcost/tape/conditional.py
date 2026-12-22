from fractions import Fraction as F
from math import factorial, log2

q = 2**32 - 99


def up_log(x):
    if x <= 1:
        return F(0)
    lo, hi = 0, 25000
    while hi - lo > 1:
        m = (lo + hi) // 2
        e = sum((F(m, 1000) ** k / factorial(k) for k in range(65)), F(0))
        if e >= x:
            hi = m
        else:
            lo = m
    v = F(hi, 1000)
    assert sum((v**k / factorial(k) for k in range(65)), F(0)) >= x
    return v


def norms():
    for n in range(1, 100):
        h = sum(F(1, i) for i in range(1, n // 6 + 1))
        assert (1 + F(n, q)) * (4 + F(2, 3) * h) < 7
    for d in range(8):
        b = 16**d
        l = 16 * b
        c = 16 ** (7 - d)
        assert l * c == 2**32
        assert (c - 1) * l < q or l <= 99
        coarse = (
            F(1)
            if b == 1
            else F(3, 4) + F(2, 3) * up_log(F(l // 6, 5)) + F(1, 3) + F(4, l) + F(3, 4)
        )
        near = F(2) if l < 4096 else F(1) + 1 / (2 - F(297, l))
        fine = (
            F(1)
            if c == 1
            else near
            + F(2, 3) * (1 + up_log(F(c // 6)))
            + F(1, 3)
            + F(11, 2 * c)
            + F(3, 4)
        )
        omitted = {x // b % 16 for x in range(99)}
        avg = F(2**32, q) * coarse * fine + F(len(omitted) * 7, 16)
        assert avg < 68
        print(
            "plane",
            d,
            "coarse",
            float(coarse),
            "fine",
            float(fine),
            "omitted digits",
            len(omitted),
            "mean L1 upper",
            float(avg),
        )


def counts():
    for s, k, h, d, e in [
        (1, 8, 0, 0, 423),
        (1, 8, 0, 40, 183),
        (1, 8, 0, 64, 39),
        (1, 5, 1, 0, 713),
        (1, 5, 1, 80, 233),
        (1, 5, 0, 640, 457),
        (0, 8, 1, 0, 935),
        (0, 8, 1, 128, 167),
        (0, 5, 1, 768, 201),
    ]:
        t = 3 - h
        b = F(2**32, q) ** (512 * t) * F(64**d, 2 ** ((5632 - 2048 * s) * t))
        tv = (16 * 68) ** (128 * k) * b / 2
        slack = -log2(float(tv * 2**e))
        print("signed", s, "rows", k, "big", h, "scalar", d, "bits", e + slack)
        assert 1 < tv * 2 ** (e + 1) < 2


if __name__ == "__main__":
    norms()
    counts()
