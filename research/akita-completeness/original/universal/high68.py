from fractions import Fraction as F

assert __debug__
q = 2**32 - 99
D = 2048
assert 2 * 32**2 < q
assert 2 * D * 99 < 2**32
assert 11264 == 1408 * 8 == 11 * 1024
assert 1024 == 128 * 8
assert q**551 > 2 ** (22 * 512 + 2048 * 3 + 220)
assert q**256 > 2 ** (8191)
assert q**255 > 2 ** (8159)
assert q**511 > 2 ** (16351)
assert 8159 + 13 * 256 - 21 * 512 - 256 > 440
assert 8191 + 11 * 256 - 20 * 512 > 760
assert 32 * 990 - 1 - 6144 - 2048 - 22 * 512 - 11 * (2047 - 990) > 220
assert 33**2 < 2**11
cost = F(0)
for r in range(1, 257):
    if r < 128:
        pivots = (r * (88 * 256 - 2048 - 511) + 255) // 256
    else:
        pivots = 88 * r - 2048 - 511
    saved = (8 * pivots - 16 * r) // 3
    assert saved - 32 * (2 * r - 1) >= 173
    cost += 8 * F(1, 2 ** (saved - 32 * (2 * r - 1)))
assert cost < F(1, 2**169)
assert cost + F(2 * 4096 * 6 * 4, 2**220) < F(1, 2**168)
assert F(1, 2**168) + F(1, 2**155) < F(1, 2**154)
a = 128 * D + 256 * 11
y = a + D * 11
h = y + D * 11
f = h + 256 * 11
g = f + 32 * D
v = g + 32 * 256
w = v + 128 * 11
f2 = w + 128 * 11
g2 = f2 + 128 * 32
end = g2 + 128 * 32
assert end < 195 * D
assert g2 - 192 * D == 256
windows = {
    6: set(range(129, 141)) - {137},
    7: set(range(150, 167)) - {158},
    8: set(range(174, 189)),
}
for r, columns in windows.items():
    cells = {48 * c - 1024 * r + i for c in columns for i in range(16)}
    assert min(cells) >= 0 and max(cells) < 1024
    assert cells.isdisjoint(range(416, 448))
    for other in set(range(12)) - set(range(6, r + 1)):
        for j in cells:
            c = (1024 * other + j) // 48
            if r == 6:
                assert c * D >= y or (c + 1) * D <= a
            if r == 7:
                assert (c + 1) * D <= y or 171 <= c < 188 or c >= 192
            if r == 8:
                assert (c + 1) * D <= f or c * D >= end
    print(r, len(cells))
assert y - a == 11 * D and a < 137 * D and 138 * D < y
assert y <= 150 * D and h - 150 * D == 11 * 256
assert 153 * D >= f and 167 * D < g
planes = {i - f // D for i in range(153, 167) if i != 158}
observed = {
    (c * D - f + i) // D for c in range(153, 167) if c != 158 for i in (0, D - 1)
}
earlier = {
    (c * D - f + i) // D for c in range(171, 185) for i in (0, D - 1) if c * D + i < g
}
assert observed.isdisjoint(earlier)
assert len(planes) == 13 and all((i + 1) * D >= f for i in (153, 166))
for i in range(256):
    touched = {(k - f) // D for k in range(f + i, g, 256) if k // D in windows[7]}
    assert len(touched) >= 13 and touched.isdisjoint(earlier)
    assert (
        len({(k - f) // D for k in range(f + i, g, 256) if k // D in windows[8]}) >= 11
    )
assert 174 * D < g < v < 189 * D < w
print("B0 and D0 intervals, Hankel costs and rank bounds checked")
