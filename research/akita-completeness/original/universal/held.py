from bridge import local, low_rows
from extension import fresh

assert __debug__
A = set(range(19)) | set(range(20, 32))
Y = set(range(20)) | set(range(55, 64))
L = set(range(39, 64))
R = set(range(28)) | set(range(44, 48))
table = {
    23: (L, L),
    24: (Y, A),
    25: (A, set(range(16)) | set(range(44, 60))),
    26: (R, R),
    27: (A, A),
    28: (Y, A),
}


def test(r, b, J):
    W, C = local(r, b, J)
    C -= set(range(32))
    assert min(W) >= 32
    return len(W) - 25, len(C) - 43


for r, (x, y) in table.items():
    a = [test(r, 2, x), test(r, 3, y)]
    assert min(h for h, c in a) == [0, 4, 6, 7, 6, 4][r - 23]
    assert min(c for h, c in a) >= (61 if r == 23 else 65)
for b in (2, 3):
    assert test(23, b, set(range(36, 64))) == (3, 49)
assert low_rows[3] == {25, 26} and low_rows[4] == {25}
assert 43 - 22 - 5 >= 1 and 43 - 42 >= 1
W = {i for i in range(32, 150) if fresh(2 * i) and fresh(2 * i + 1)}
assert len(W) == 45
assert 254 - 32 - len(W) - 65 - 22 - 5 == 85
assert 32 * 16 >= 2 * 240 and 256 * 32 == 64 * 128
assert 64 * 2 + 128 * 32 * 2 // 128 == 192
print("L4 mixed designs: hold 512 setup cells, D2 and both binary layers")


def reordered():
    a = set(range(44))
    b = set(range(64)) - set(range(20, 40))
    for r, band, J, correction in [
        (25, 2, a, 58),
        (25, 3, b, 64),
        (26, 2, a, 58),
        (26, 3, a, 58),
    ]:
        positions, free = local(r, band, J)
        free -= set(range(32))
        assert len(positions) == 44 and len(free) == correction
        assert correction >= 43 and min(correction - 22 - 5, correction - 42) > 0
        assert len(positions) - 19 == 25
        for j in free:
            for t in range(66, 109):
                start = 8 * (256 * t - 16768)
                assert start <= 11 * ((start + 8 * j) // 11)
                assert 11 * ((start + 8 * j + 7) // 11 + 1) <= start + 2048
    d = 2 * 2048 + 511 + 511 + 2047 + 4 * 511 + 2 * 255 + 119 * 128
    assert d == 24951
    assert min(4 * (25 * 1024 * s - d) - 32 * 64 * s for s in (1, 2)) == 548
    assert len(W) - 19 == 26
    assert 4 * (26 * 1024 - (4096 + 511 + 2047 + 511 + 2044 + 120 * 128)) - 4096 > 4000
    print("L4 three and four rows: correct the interior first, fixed rank <=19")


reordered()
