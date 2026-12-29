from fractions import Fraction as F

assert __debug__
q = 2**32 - 99
assert 2 * 2048**2 < q
assert 2 * 2048 * 99 < 2**32
cost = F(0)
for r in range(1, 257):
    if r < 128:
        pivots = (r * (88 * 256 - 4095 - 511) + 255) // 256
    else:
        pivots = 88 * r - 4095 - 511
    saved = 3 * pivots - 8 * r
    assert saved - 32 * (2 * r - 1) >= 173
    cost += 8 * F(1, 2 ** (saved - 32 * (2 * r - 1)))
assert cost < F(1, 2**169)
J = {5: range(128, 192), 6: range(192, 320), 7: range(320, 416), 8: range(448, 576)}
for a, cells in J.items():
    for s in range(15 if a == 8 else 16, 23):
        assert all((1024 * s + j - 15808) // 128 == a + 8 * (s - 16) for j in cells)
        offsets = {(j - 448) % 128 for j in cells}
        assert set(range(64)) <= offsets or set(range(64, 128)) <= offsets
    if a < 8:
        assert all(96 <= 96 + j // 32 <= 108 for j in cells)
A = {48 * c - 6 * 1024 + i for c in (141, 142) for i in range(16)}
for r in range(12):
    for cells in J.values():
        assert all((1024 * r + j) // 48 not in range(140, 152) for j in cells)
    if r != 6:
        assert all((1024 * r + j) // 48 not in range(140, 152) for j in A)
assert all(
    j not in range(416, 448) for j in A | set.union(*(set(s) for s in J.values()))
)
assert q**1024 > 2 ** (512 * 6 + 29000)
assert q**255 > 2 ** (15 * 512 + 470)
assert F(1, 2**169) + F(14, 2**29000) + F(8192, 2**470) < F(1, 2**168)
print("earlier high quotient and inactive stripes checked")
