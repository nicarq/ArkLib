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
assert sorted(j for group in groups for j in group) == list(range(0, 64, 2))
for j in range(4, 640):
    assert 640 <= j + 660 < 1408 and 660 % 55 == 0
assert 4 * 2048 >= 128 * 32
assert 4 * 2048 >= 256 * 32
p = 15 + 11 + 2
d = 510 + 2047 + 511 * 5 + 255 + 40 * 128


def appearances(r):
    return {
        (64 * r + v - 988) % 120
        for v in range(4, 64)
        if v % 8 >= 4 and 0 <= 64 * r + v - 988 < 480
    }


for g in groups:

    def chosen(b, group=g):
        return [r for r in range(30) if (30 + 10 * r + b) % 64 // 2 * 2 in group]

    assert sum(len(chosen(b)) for b in range(10)) <= 40
    rows = []
    for b in range(10):
        hits = [r for r in chosen(b) if 15 <= r <= 22]
        assert len(hits) == 1
        r = hits[0]
        rows.append(r)
        assert len(appearances(r)) >= 20
        assert all(x % 8 < 4 for x in appearances(r))
    assert rows[0] == rows[1] and rows[2] == rows[3]
    assert len(appearances(rows[0]) | appearances(rows[2])) >= 52
for start in (0, 128):
    edges = [(v % 30, 30 + v % 11) for v in range(start, start + 128) if v % 8 >= 4]
    vertices = {0}
    for _ in range(41):
        for i, j in edges:
            if i in vertices or j in vertices:
                vertices.update([i, j])
    assert len(vertices) == 41
assert min(52 - p, 20 - 2) == 18
assert 4 * (18 * 1024 - d) - 32 * 4 * 128 >= 9500
assert 8 * 7 * 2 * F(1, 2**9500) + F(1, 2**309) < F(1, 2**308)
print("Eight groups, one F-source per band, total loss below 2^-308.")
