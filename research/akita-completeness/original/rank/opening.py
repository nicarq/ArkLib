from fractions import Fraction as Rational
from math import comb

from geom import loss, region, regions

assert __debug__
q = 2**32 - 99


def atom(n):
    return Rational(
        sum(
            (-1) ** k * comb(n, k) * comb(7 * n // 2 - 8 * k + n - 1, n - 1)
            for k in range(7 * n // 16 + 1)
        ),
        8**n,
    )


assert atom(160) < loss(6)
assert atom(512) < loss(7)
cnt = min(sum((8 * j + i) % 11 < 9 for j in range(4, 252)) for i in range(11))
assert cnt == 202
erasure = Rational(31 + 12, 32) ** 404 / 12**122
assert erasure * 43 * 128 < loss(250)
assert q % 16 == 13
weight = 4 * Rational(q**2 + q + 1, 1) * Rational(q**2 - 1, q**4 - 1) ** 4
assert weight < loss(188)
for r in [0, 2, 4]:
    ratios = [r, r + (6 if r == 4 else 12), r + 24, r + 48, r + 96]
    assert len({i % 6 for i in ratios}) == 1
    last = -1
    for v in ratios[1:]:
        k = (v ^ r).bit_length() - 1
        assert k > last
        last = k
assert all((2 * u + 24) in [64, 66, 68, 72, 80] for u in [20, 21, 22, 24, 28])


def rsum(n):
    return 4 * loss(6 * n - 32) / (1 - loss(6 * n - 64))


def common(n):
    return loss(6 * 256) + 2 * loss(6 * n) + 255 * loss(7 * (n - 1))


budget = 0
for g, k, W, F, O in regions():
    R = region(W, F)
    U = {u for u in range(66, 109) if 2 * u + 1 in R}
    assert len(U) >= 26
    for b, a in O:
        slots = {32 * (b - 12) + v for v in range(32) if 64 * a + 2 * v + 1 in R}
        if b == 12:
            assert {20, 21, 22, 24, 28} <= slots
        if b == 13:
            assert {52, 53} <= slots
        if b == 14:
            assert 90 in slots
        if b == 14 and a == 3:
            assert 64 * a + 2 * (90 - 64) + 1 >= 220
    if not O or g == 10:
        budget += common(len(U))
    elif g in [5, 6, 8]:
        assert len(U) >= 38
        budget += rsum(len(U) - 1)
    elif g == 11:
        assert len([u for u in U if u < 96]) >= 24
        assert len([u for u in U if u >= 96]) >= 12
        budget += rsum(len(U))
        for h in [1, 2]:
            for r in range(257):
                d = max(64 * h - 12, abs(128 * h - r))
                bits = 6 * (24 * d + 12 * r) - 32 * (64 * h + 2 * r - 1)
                assert bits >= 6000
                budget += 8 * loss(min(bits, 7000))
    else:
        raise AssertionError
assert budget < loss(153)
new = 2 * (budget + erasure * 43 * 128 + loss(6 * 256)) + loss(256) + weight
assert new + loss(149) < loss(148)
print("D and openings", float(new))
