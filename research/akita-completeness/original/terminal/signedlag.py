import itertools
from fractions import Fraction as F
from functools import cache
from math import comb, isqrt, prod

from e4 import P, bigexp, cosine
from signgrid import base, characteristic, even, level
from tilted4 import rho
from tworow import cut, nextbit, odd, rounding, signs

from terminal import Q, explow

assert __debug__
single = (base, F(".292"), F(".215"), F(".181"), 1, 1)
mom = (5633, 385, 33)
lift = (83, 24, 7)
maxvar = (0, 4410000, 3600000, 3030000, 2740000, 2600000, 2540000, 2510000)
maxj = (0, 3350, 3350, 3350, 3350, 2310, 1600, 1160)
rarity = (
    0,
    F("79.02"),
    F("70.77"),
    F("63.66"),
    F("57.28"),
    F("51.45"),
    F("46.06"),
    F("41.06"),
)


def charactercheck():
    signs()
    rounding()

    def v(i):
        return cut + (1 - cut) * characteristic(i, 0)

    def b(i):
        return odd if i % 2 else nextbit if level(i) < 4 else F(1)

    for i in range(32):
        assert characteristic(i, rho) <= single[level(i)] ** 2
        assert v(i) <= b(i) ** 2
        for j in range(32):
            assert (
                characteristic(i + j, rho) * characteristic(i - j, rho)
                <= (single[level(i)] * single[level(j)]) ** 2
            )
            assert v(i + j) * v(i - j) <= (b(i) * b(j)) ** 2

    def a(h):
        return F(P, P - cosine(2 * h)[1])

    assert sum(a(i) * a((16 - i) % 32) for i in range(1, 32) if i != 16) < 171
    assert sum(a(i) ** 2 for i in range(1, 32)) < 5883
    for e in range(3):
        terms = [(a(i), a((i + 16) % 32)) for i in range(1, 32) if level(i) == e]
        assert sum(x * (x + y) for x, y in terms) < mom[e]

        def root(x):
            return F(isqrt(x * 10**20 // 1) + 1, 10**10)

        assert (
            sum(root(x / 2) * (root(x / 2) + root(y / 2)) for x, y in terms) < lift[e]
        )


def count(d):
    return min(254, 2 * (465 // sum(i // d for i in range(31))))


def charge(d, fn):
    w = [fn(i) for i in range(d, 32)]
    assert all(x >= y for x, y in itertools.pairwise(w))
    return sum((w[i - d] - w[i - d + 1]) * count(i) for i in range(d, 31)) + 254 * w[-1]


def signedvariance(d):
    u = base**2

    def weight(i):
        return max(u**j * even ** (i - j) * (1 + 3 * u**j) / 4 for j in range(1, i + 1))

    v = 5883 + 171 * F(".033") + 128 * 171**2 * base**31
    v += 127 * (F(1, 4) + 4 * single[3] ** 2 + 171**2 * u**31)
    v += mom[0] * charge(d, weight)
    for e in (1, 2):
        v += mom[e] * charge(d, lambda i, e=e: single[e + 1] ** i)
    return 416 * v


def signedround(d):
    v = 127 * (F(1, 4) + 37**2 * 50 * odd**31 + 22**2 * 50 * nextbit**31) + 2 * 32
    v += charge(d, lambda i: min(1, 50 * nextbit**i)) * (
        sum(lift) if d <= 4 else lift[0]
    )
    return 2 * (F(31, 2) ** 2 + v)


def verify():
    charactercheck()
    assert 33 * 29 > 31 * 30
    assert odd**2 <= nextbit
    assert 114688 * (6 * 5952 * 37 * odd**31 + F(1, 4)) < 400000
    for d in range(1, 8):
        n = sum(comb(256, i) * comb(30, i - 1) for i in range(1, d + 1))
        assert 127 * n * bigexp(rarity[d]) < Q * 2**129
        assert signedvariance(d) < maxvar[d]
        assert signedround(d) < maxj[d]
        print(d, float(rarity[d]), float(signedvariance(d)), float(signedround(d)))


@cache
def tail():
    def mean(c, up):
        def factor(z):
            return F(bigexp(z), Q) if up else F(explow(z), Q)

        return sum(factor(c * j) for j in range(1, 16)) / 16 + F(1, 16)

    beta = F(".0045")

    def cap(w):
        return max(
            sum(
                F(bigexp(beta * F(3, 2) * w * (16 - abs(j)) ** 2), Q)
                for j in range(k - 8, 8, 2)
            )
            / 8
            for k in range(2)
        )

    a = mean(3 * rho, True) / mean(rho, False) ** 3
    assert a > 1
    b = prod(cap(w) ** n for w, n in [(1, 32), (2, 96)]) * F(
        Q, explow(beta * F(3, 2) * 224 * F("85.5"))
    )
    u = F(".000151")
    assert a**128 * b**2 < (F(1, 5000) * F(explow((beta - u) * 24500), Q)) ** 3


@cache
def loglow(step, d):
    t = F(1025 * step, 1024 * 10**6)
    assert t <= F(".000151")
    c = 24500
    mean = 224 * (F("85.5") + 171 * base**31 + F(".033") / 2)
    return mean * t + maxvar[d] * (F(bigexp(t * c), Q) - 1 - t * c) / c**2 + F(1, 5000)


if __name__ == "__main__":
    verify()
    tail()
