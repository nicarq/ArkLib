from math import comb

from opening import Rational, atom, loss, new, q, region, regions

assert __debug__


def k(t, c):
    assert (256 * t + c) % 6 == 0
    return (256 * t + c) // 6


def col(t):
    return 226 if t == 26 else 2 * t + 24


assert k(20, 10) == 855 and k(52, 8) == 2220
assert k(54, 0) == 2304 and k(26, 226) == 1147
assert [k(t, col(t)) for t in (20, 21, 22, 24, 28)] == [
    43 * t + 4 for t in (20, 21, 22, 24, 28)
]
assert all(k(t, col(t)) in range(5, 1489) for t in range(4, 35))
assert len({col(t) for t in range(4, 35)}) == 31
assert 8 * 128**3 + sum(128**i for i in range(5)) < q // 2
for n in (855, 2220):
    assert n % 5 < 4
for g, case, W, F, O in regions():
    R = region(W, F)
    assert 226 not in W
    assert len(R & set(range(92, 254, 2))) - 30 >= 36
    for b, a in O:
        slots = {32 * (b - 12) + v for v in range(32) if 64 * a + 2 * v + 1 in R}
        if b == 12:
            assert {20, 21, 22, 24, 26, 28} <= slots
        if b == 13:
            assert {52, 53, 54} <= slots
C12 = {col(t) for t in (20, 21, 22, 24, 26, 28)} | {11}
C13 = (set(range(2, 256, 6)) - {8}) | {9}
for C in [C12, C13]:
    for i in range(8):
        assert {j >> i & 1 for j in C} == {0, 1}
assert 8 not in [2, 14, 26, 50, 98]
assert (
    min(
        sum(all((8 * (4 * j + i) + p) % 11 < 9 for i in range(4)) for j in range(1, 63))
        for p in range(11)
    )
    == 16
)
assert (
    min(
        sum((8 * j + p) % 11 < 9 and j >> i & 1 == v for j in range(4, 252))
        for p in range(11)
        for i in range(8)
        for v in range(2)
    )
    >= 100
)
assert atom(32) < loss(5)
erasure = Rational(43, 32) ** 128 / 12**48 * 43 * 128
assert erasure < loss(104)
assert (
    min(
        5 * (24 * max(64 * h - 12, abs(128 * h - r)) + 12 * r)
        - 32 * (64 * h + 2 * r - 1)
        for h in (1, 2)
        for r in range(257)
    )
    >= 3504
)
common = loss(5 * 256) + 2 * loss(5 * 26) + 255 * loss(7 * 25)
relation = 4 * loss(5 * 37 - 32) / (1 - loss(5 * 37 - 64))
budget = 141 * (common + relation + 2 * 257 * 8 * loss(3504))
assert budget < loss(120)
discard = Rational(4 * comb(12, 2) + comb(6, 4), q**8) + Rational(24 * 11, q**6)
extra = (
    discard
    + Rational(30, q**4) * 2 * (erasure + budget + loss(5 * 256))
    + Rational(24, q**4) * (2 * Rational(q**2 - 1, q**4 - 2) + loss(128))
)
assert extra < loss(183)
assert new + loss(149) + extra < loss(148)
print("Additional mass", float(extra), "total", float(new + loss(149) + extra))
