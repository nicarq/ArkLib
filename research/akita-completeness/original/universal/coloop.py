from fractions import Fraction
from math import gcd

assert __debug__

q = 2**32 - 99
assert 18 * Fraction(5 * 8**9, q) ** 256 < Fraction(1, 2**679)
assert Fraction(2**32, q) ** (16 * 1024) < Fraction(101, 100)
for r in range(16, 29):
    lo = 4 + 8 * (r - 16)
    for c in range(1024):
        j = c // 64
        index, plane = divmod(1024 * r + c - 15808, 128)
        assert index == lo + (j + 1) // 2
        assert plane // 64 == (j + 1) % 2
        assert plane % 64 == c % 64
    indices = {
        (256 * t + c - 16768) // 11
        for t in range(lo, lo + 9)
        for c in range(256)
        if 256 * t + c >= 16768
    }
    assert bool(indices) == (r >= 23)
    assert len(indices) <= 211
    if r >= 24:
        assert 256 * lo >= 16768 and 256 * (lo + 9) <= 28032
for p in (1, 2, 4, 8, 16):
    assert 11 * p <= 256 and gcd(256, 11 * p) == p
for a, b in ((0, 15), (7, 8)):
    assert all((a ^ b) >> j & 1 for j in range(4))
for g in range(212):
    assert max((c + g + 8) // 11 + 1 for c in range(11)) == (g + 29) // 11
for r in range(24, 29):
    lo = 4 + 8 * (r - 16)
    starts = [256 * t - 16768 for t in range(lo, lo + 9)]
    for w in range(212):
        count = min(
            sum((a + j + w + 8) // 11 - (a + j) // 11 + 1 for a in starts)
            for j in range(11)
        )
        assert count <= max(81, w)
        assert (count <= w) == (w >= 81)
        if w == 0:
            assert count == 15
for w in range(84):
    starts = [256 * t - 16768 for t in range(65, 69)]
    count = min(
        sum((a + j + w + 8) // 11 - (a + j) // 11 + 1 for a in starts)
        for j in range(128, 139)
    )
    assert count <= max(10, w)
    assert (count <= w) == (w >= 10)
    if w == 0:
        assert count == 6
assert (256 * 69 - 16768 + 10) // 11 == 82
