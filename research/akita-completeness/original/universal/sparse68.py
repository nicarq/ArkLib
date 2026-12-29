from fractions import Fraction as F
from math import comb

assert __debug__
q = 2**32 - 99
D = 2048
assert 2 * 2048**2 < q
assert 469 * 6 <= 11 * 256 and 256 * 6 <= 6 * 256
assert 640 + 11 < 1408
pairs = [(141, 142), (143, 144), (146, 147)]
offsets = lambda r, cs: {48 * c - 1024 * r + i for c in cs for i in range(16)}
for a, cols in enumerate(pairs, 1):
    j = offsets(6, cols)
    assert len(j) == 32 and min(j) >= 448 and max(j) < 1024
    assert 140 * D + 3 * 256 <= min(cols) * D < (1 + max(cols)) * D <= 151 * D + 3 * 256
    assert 2 * D >= 11 * 256
    for r in range(15, 23):
        assert {(r * 1024 + k - 15808) // 128 for k in j} == {8 * (r - 15) + a}
    for r in set(range(12)) - {6}:
        assert all((1024 * r + k) // 48 not in range(140, 152) for k in j)
assert q**255 > 2 ** (15 * 512 + 470)
assert 2 * 12 - 1 == 23 and 2 * (32 - 23) == 18
assert 9 * F(comb(127, 64), 2 ** (8 * 64)) + F(1, 2 ** (9 * 128)) < F(1, 2**380)
d = 255
for _ in range(2):
    d -= (d - 63 + 1) // 2
assert d == 111
cells = offsets(8, range(172, 192))
assert len(cells) == 320 and min(cells) == 64 and max(cells) == 991
assert not set(range(416, 448)) & cells
for k in cells:
    for r in set(range(12)) - {6, 7, 8}:
        c = (1024 * r + k) // 48
        assert c < 128 or c >= 193
    for r in range(17, 23):
        assert 11 <= (r * 1024 + k - 15808) // 128 <= 60
f = 152 * D + 6 * 256
g = f + 32 * D
v = g + 32 * 256
w = v + 128 * 11
f2 = w + 128 * 11
g2 = f2 + 128 * 32
assert 172 * D < g < v < w < f2 < 192 * D < g2 < 193 * D
for i in range(256):
    assert (
        len({(k - f) // D for k in range(f + i, g, 256) if 172 * D <= k < 192 * D})
        == 13
    )
assert 192 * D - f2 == 30 * 128
assert 255 - 111 == 144
assert q ** (256 + 144) > 2 ** (14 * 512 + 19 * 256 + 2 * 128 + 500)
assert 4 * 256 * 99 < 2**32
assert F(1, 2**168) + 2 * F(2, 2**190) + 2 * 4096 * F(2, 2**470) < F(1, 2**167)
assert F(1, 2**167) + F(1, 2**155) < F(1, 2**154)
print("support range, B0 and first compression checked")
