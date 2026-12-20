from fractions import Fraction as F
from functools import cache
from math import ceil, comb

Q = 2**32 - 99
SHELL = 2**87
OUTER = F(251, 250)
H = (0, 1, 60, 7200, 864000)
DENSITY = F(51, 50)
MISS = F(1, 10**17)


@cache
def hits(n, k, limit, j):
    if not k or not limit or j < 0 or j >= n:
        return 0
    if limit == comb(n, k):
        return comb(n - 1, k - 1)
    first = comb(n - 1, k)
    if j == n - 1:
        return max(0, limit - first)
    return hits(n - 1, k, min(limit, first), j) + hits(
        n - 1, k - 1, max(0, limit - first), j
    )


def twos(j):
    complete = SHELL // comb(64, 31)
    return F(
        sum(
            comb(j, x) * comb(63 - j, 31 - x) * hits(33, 10, complete, j - x)
            for x in range(32)
        ),
        SHELL,
    )


@cache
def binomial_tail(p, cut):
    a, b = p, 1000 - p
    term = b**1024
    total = 0
    for i in range(cut):
        total += term
        term, remainder = divmod(term * a * (1024 - i), b * (i + 1))
        assert remainder == 0
    return F(ceil(F(total * 10**20, 1000**1024)), 10**20)


@cache
def cosine(j):
    j = min(j % 32, 32 - j % 32)
    x = F(3141 * j, 32000)
    value = 1 - x * x / 2 + x**4 / 24
    return F(ceil(value * 10**10), 10**10)


def peak(a, b):
    total = 1
    for j in range(1, 16):
        term = cosine(j) ** a * cosine(2 * j) ** b
        total += 2 * F(ceil(term * 10**16), 10**16)
    return total


def density():
    complete = SHELL // comb(64, 31)
    assert F(complete * comb(63, 30), SHELL) > F(484, 1000)
    assert min(twos(j) for j in range(64)) > F(133, 1000)
    assert comb(31, 10) <= complete
    exchange = F(2 * comb(62, 30) * comb(30, 10), SHELL)
    assert exchange > F(175, 1000)
    assert 32 * binomial_tail(484, 301) + binomial_tail(175, 32) < MISS
    total = F()
    previous = peak(300, 0) ** 32
    for a in range(300, 496, 5):
        b = max(0, 133 - (495 - a) * 4 // 5)
        fail = min(1, binomial_tail(484, a + 1) + binomial_tail(133, b))
        value = peak(a, b) ** 32
        assert value <= previous
        total += (previous - value) * fail
        previous = value
    assert total + previous < DENSITY**32
    print("32nd density moment in millionths", ceil(10**6 * (total + previous)))


def exceptions():
    assert 1 + 3 * F(comb(63, 31) * comb(32, 9), SHELL) <= F(3, 2)
    assert 1755 == 3 * (8**4 - 1) // 7
    t = F(1, 25)
    exponent = 1755 * t - 1024 * (t * t * 3 * 28 / 4 + t**4 * (4 * 28) ** 2 / 32)
    assert exponent > F(347, 10)
    assert F(2718, 1000) ** 347 > F(2 * 10**15, 3) ** 10
    assert 350 * 5 * t - 1024 * ((5 * t) ** 2 * 3 / 4 + (5 * t) ** 4 * 16 / 32) > F(
        347, 10
    )
    high = F(256 * 15, 10**16)
    alternating = MISS + (DENSITY * F(3, 8)) ** 32
    assert alternating < F(1, 10**13)
    zero = MISS + (DENSITY / 32) ** 16
    point = F(12 * 256 * 33, Q**4)
    assert 4**2 * 60**4 < Q and 4 * H[4] * 4 * 8 < Q
    assert 0 < (16**8 - 1) // 15 < Q
    assert OUTER * (
        high + alternating + point + zero + F(1, 2**84) + F(1, 2**50) + F(1, 2**700)
    ) < F(1, 2**39)
    print(
        "upper raw high and zero losses in attounits",
        ceil(10**18 * high),
        ceil(10**18 * zero),
    )


if __name__ == "__main__":
    density()
    exceptions()
