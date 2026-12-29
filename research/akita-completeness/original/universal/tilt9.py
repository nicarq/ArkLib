from fractions import Fraction as F
from math import factorial

assert __debug__
q = 2**32 - 99
eta = F(2**32, q)
r = F(224, 10**6)
A = 224 * 8 * 1540
B = 224 * 8 * F(1029, 2)
W = 224 * 8 * (16204 + 513)
N = 448


def above(x):
    def up(t):
        return F(-((-t * 10**28) // 1), 10**28)

    m = up(1 / (1 - x / 2**20))
    for _ in range(20):
        m = up(m * m)
    return m


def upperword(x):
    return (
        (sum(above(x * j * j) for j in range(-16, 16)) / 32) ** 6
        * (1 + 2 * above(x) + above(4 * x))
        / 4
    )


def check():
    assert (
        sum((r * W) ** i / factorial(i) for i in range(N)) + above(r * A) * F(W, A) ** N
        < 2**2600
    )
    h = F(N, B)
    cost = (
        above(r * (A - B))
        * (B / A) ** N
        * upperword(h) ** 256
        * upperword(2 * h) ** 768
    )
    assert cost * 2**40 < (1 + F(N, 2**15)) ** (2**15)
    assert 2**2600 * F(1, q**128) < F(1, 2**1400)
    for d in range(2, 13):
        assert 36 * 2 ** (3072 * d) * 2 ** (2 * 4000) < q ** (4 * 64 * d)
    assert 7 * 2**30000 < q**1024
    assert 2 * F(96, 1000) * 1024 / F(".88") < r * 10**6


def logword(x, upper):
    def term(j):
        y = x * j * j
        assert y < 1
        return sum(y**i / factorial(i) for i in range(13)) + (
            2 * y**13 / factorial(13) if upper else 0
        )

    def lg(seq):
        f = sum(map(term, seq)) / len(seq)
        y = (f - 1) / (f + 1)
        assert 0 < y < F(1, 10)
        d = sum(2 * y ** (2 * i + 1) / (2 * i + 1) for i in range(7))
        v = d + (3 * y**15 if upper else 0)
        return F(-((-v * 10**16) // 1) if upper else (v * 10**16) // 1, 10**16)

    return 6 * lg(range(-16, 16)) + lg([0, 1, 1, 2])


def logcell(t, upper):
    return 32 * logword(t, upper) + 96 * logword(2 * t, upper)


if __name__ == "__main__":
    check()
    for k in (100, 82, 70, 80, 66, 74, 72, 68, 64, 60):
        s = F(9 * k, 10**7)
        v = 8 * ((s / r) * logcell(r, True) - logcell(s, False)) + F(1, 10**8)
        print(k, float(v))
        assert v < F(".72")
