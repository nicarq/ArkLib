assert __debug__
from fractions import Fraction as F

q = 2**32 - 99
assert 256 % 30 == 16 and 15 * 256 % 30 == 0
for j in range(32, 256):
    assert 256 <= j + 275 < 1408 and 275 % 5 == 275 % 11 == 0
assert 224 >= 2 * 110 and 224 >= 8 * 28
assert 224 - 128 >= 67
assert 32 - 11 == 21
assert 80 - 30 - 11 + 1 == 40
assert 32 + 32 - 30 - 11 - 11 + 1 == 13
assert len({j % 11 for j in [224, 225, 254, 255]}) == 4
for j in range(40, 120):
    assert 20 <= j // 2 < 60
    assert (27 * 8 + j) % 120 == j - 24
    assert 60 <= 55 + j // 8 < 110
    assert 60 <= 82 + j // 8 < 110
for j in range(88, 120):
    assert 44 <= j // 2 < 60
phases = [i + j // 8 for i in (55, 82) for j in range(88, 120, 8)]
assert len({t % 11 for t in phases}) == 8 and min(phases) >= 66 and max(phases) <= 108
assert F(2**32, q) ** (15 * 2048) < F(101, 100)


def rank_price(c):
    ratio = F(q**3, 16**c)
    return 2 * ratio / (1 - ratio) + F(q**1022, 16 ** (c * 256))


assert 2 * (rank_price(102) + rank_price(156)) + F(1, 2**677) < F(1, 2**309)


def raw(j):
    return [
        (r, (1024 * r + j - 15808) // 128)
        for r in range(30)
        if 0 <= 1024 * r + j - 15808 < 60 * 128
    ]


for j in range(512):
    left, right = raw(j), raw(j + 512)
    assert all(set(range(16, 21)) <= {r for r, t in a} for a in (left, right))
    assert len(left + right) == len({t % 15 for r, t in left + right}) == 15
print("F-grid changes, four outer products and response families checked.")
edges = [(j % 30, 30 + j % 11) for j in range(32, 120)]
seen = {0}
for _ in range(41):
    for i, j in edges:
        if i in seen or j in seen:
            seen.update([i, j])
assert len(seen) == 41
assert next(i for i in range(1, 16) if pow(q, i, 15) == 1) == 4
assert 128 % 15 == 8
assert 2 * 1023 == 2046
