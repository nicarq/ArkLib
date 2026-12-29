import itertools
from fractions import Fraction as F
from math import comb, log2

assert __debug__
Q = 2**32 - 99


def packet_lengths(j, upper):
    h = Q // 2
    L = 8**j
    if upper:
        a, b = divmod(Q, 8 ** (11 - j))
        return [(a, 8 ** (11 - j) - b), (a + 1, b)]
    lo = (4 * (L - 1) // 7 - h) % L
    hi = (4 * (L - 1) // 7 + h) % L
    return [(L - lo, 1), (hi + 1, 1), (L, (Q - (L - lo) - (hi + 1)) // L)]


def weight(n, m, r):
    H = (3 * n * n + 1) // 4

    def side(x):
        return sum((n - e) * ((n - e) // m) for e in range(x, n, m))

    return F(m * m * (side(r) + side(m - r)), n * H)


def power(r, g, eps):
    d = F(21, 128)

    def mass(i):
        return sum(comb(i, j) * (-d) ** j * comb(2 * j, j) for j in range(i + 1))

    return sum(
        comb(44, i) * g**i * (1 - g + eps) ** (44 - i) * mass(i) ** r for i in range(45)
    )


def deficit(j, upper, g):
    lengths = packet_lengths(j, upper)
    m = 8 ** (j - 1)
    points = {1, m}
    for n, _ in lengths:
        b = n % m
        points.update([b + 1, m - b])

    def f(r):
        return sum(F(n * c, Q) * weight(n, m, r) for n, c in lengths)

    return sum(
        F(y - x, m) * max(F(0), g - min(f(x), f(y - 1)))
        for x, y in itertools.pairwise(sorted(points))
    )


for upper, g, eps, exponent in (
    (True, F(17, 24), F(3, 10**8), 298),
    (False, F(759, 1000), 0, 303),
):
    assert max(deficit(j, upper, g) for j in range(2, 11)) <= eps
    for k in range(1, 10):
        v = power(k, g, eps)
        assert v**100 * (1 << (exponent * k)) <= 1
        print(upper, k, -log2(v) / k)
partial = 16 * 64 * sum(range(10))
complete = 176 * 64 * 10
assert partial + complete == 44 * 4096 - 21504
pivots = (4776 // 3) * 44
assert partial == 46080 and pivots == 70048
assert 298 * partial + 311 * (pivots - partial) > 300 * pivots
for j in range(1, 10):
    for upper in (True, False):
        assert sum(n * c for n, c in packet_lengths(j + 1, upper)) == Q
