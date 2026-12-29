assert __debug__
from fractions import Fraction as F

q = 2**32 - 99
groups = [
    [52, 20, 4, 6],
    [62, 30, 14, 16],
    [8, 0, 12, 26],
    [18, 54, 22, 36],
    [28, 40, 2, 24],
    [38, 10, 56, 34],
    [48, 60, 32, 44],
    [58, 50, 42, 46],
]
for g in groups:
    count = 0
    for b in range(4):
        rows = [r for r in range(30) if (30 + 10 * r + b) % 64 // 2 * 2 in g]
        assert sum(15 <= r <= 22 for r in rows) == 1
        assert sum(23 <= r <= 29 for r in rows) <= 1
        count += sum(not 15 <= r <= 22 for r in rows)
    assert count <= 16


def connected(positions):
    seen = {0}
    edges = [(j % 30, 30 + 11 * (j // 128) + j % 11) for j in positions]
    for _ in range(52):
        for i, j in edges:
            if i in seen or j in seen:
                seen.update((i, j))
    assert len(seen) == 52


def allowed(j):
    return 4 <= j < 256 and not 40 <= j < 88 and not 216 <= j < 224


C = [j for j in range(4, 256) if allowed(j) and j % 4 >= 2 and not 128 <= j < 195]
connected(C)
for b in range(4):
    active = [64 * b + v for v in range(64) if allowed(64 * b + v) and v % 8 < 2]
    assert len(active) - (any(128 <= j < 195 for j in active)) >= 8
    for r in range(24, 29):
        indices = [64 * r + (j % 64) - 988 for j in active]
        assert len({i % 88 for i in indices}) == len(active)
        assert all(i % 8 in (4, 5) and 66 <= i // 8 <= 108 for i in indices)
    for j in active + C:
        for s, n in [(55, 27), (82, 28)]:
            if j < 8 * n:
                assert s + j // 8 < 60 or 66 <= s + j // 8 <= 108
                assert j % 8 not in (4, 5)
for j in C:
    assert (j + 4) % 8 not in (4, 5)
S = [
    j
    for j in range(32, 256)
    if not 80 <= j < 88 and not 216 <= j < 224 and not 36 <= j % 64 < 44
]
connected(S)
for b in range(4):
    active = list(range(64 * b + 36, 64 * b + 44))
    assert all((64 * 23 + (j % 64) - 988) // 8 == 65 for j in active)
    for j in active + S:
        for s, n in [(55, 27), (82, 28)]:
            if j < 8 * n:
                assert s + j // 8 not in (65, 109)
C29 = [
    j
    for j in range(32, 256)
    if j % 64 not in [*range(22, 26), *range(27, 43), *range(47, 53)]
]
connected(C29)
assert 29 * 1024 + 27 * 16 == 30128 and 29 * 1024 + 43 * 16 == 30384
assert 29 * 1024 + 22 * 16 == 30048 and 29 * 1024 + 26 * 16 == 30112
assert 29 * 1024 + 47 * 16 == 30448 and 29 * 1024 + 53 * 16 >= 30536

for n, d in [
    (8, 510 + 255 + 2047 + 511 * 5 + 15 * 128),
    (7, 2047 + 511 * 5 + 15 * 128),
]:
    for s in (1, 2):
        assert 4 * (n * 1024 * s - d) - 32 * 64 * s > 500
for s in (1, 2):
    assert 15 * 1024 * s - 510 - 2047 - 511 * 5 - 15 * 128 - 32 * 64 * s > 5000
assert F(2**32, q) ** (11 * 2048 + 1024) < 2
assert F(1, 2**308) + F(1, 2**679) + F(1, 2**3067) + F(1, q**2048) + 8 * 4 * 3 * 2 * F(
    1, 2**500
) < F(1, 2**307)
print("Seven late sources, total loss below 2^-307 including F comparisons.")
