assert __debug__
from fractions import Fraction as F

q = 2**32 - 99
R = F(1001, 1000)
S = F(101, 100)
rho = F(2**32, q)


def first(d):
    return F(127**d, 2 ** (54 * d))


assert sum(q**d * first(d) for d in range(4)) < R
assert F(1, 2**256) + first(4) < F(1, 2**187)
assert rho**255 * F(5, 4) ** 127 < 2**42
assert F(1, q**2048) + rho**256 * (
    F(1, 2**179) + F(1, 2**187) + R * F(2 ** (256 + 42 + 6), 2 ** (4 * 119))
) < F(1, 2**163)
assert 65536 - 4 * 2048 == 28 * 2048
assert {i // 2048 for i in range(8192)} == set(range(4))
assert {i // 2048 for i in range(8192, 65536)} == set(range(4, 32))
assert len({(i // 2048, i % 256 // 128) for i in range(8192, 65536)}) == 56
assert all(128 <= i + 120 < 195 for i in [*(k + 8 for k in range(25, 56)), 69, 71])
assert all(32 <= j < 120 and j + 120 >= 195 for j in range(75, 86))
assert all(32 <= j and j + 11 < 120 for j in range(75, 93))
assert all(14 <= k // 16 < 22 for k in range(224, 352))
assert all(k // 16 == 26 for k in range(416, 432))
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


def permitted(v):
    return v % 8 >= 4 and v not in range(14, 22)


def entries(r):
    return {
        (64 * r + v - 988) % 120
        for v in range(64)
        if permitted(v) and 0 <= 64 * r + v - 988 < 480
    }


for g in groups:
    rows = []
    for b in range(10):
        [r] = [r for r in range(15, 23) if (30 + 10 * r + b) % 64 // 2 * 2 in g]
        rows.append(r)
        assert len(entries(r)) >= 20
    assert len(entries(rows[0]) | entries(rows[2])) >= 48
for start in (0, 128):
    edges = [
        (v % 30, 30 + v % 11) for v in range(start, start + 128) if permitted(v % 64)
    ]
    vertices = {0}
    for _ in range(41):
        for i, j in edges:
            if i in vertices or j in vertices:
                vertices.update([i, j])
    assert len(vertices) == 41
assert min(48 - 28, 20 - 2) == 18
floors = [[142, 116, 94], [117, 94, 77], [96, 77, 61]]
price = sum(
    F(1, 2 ** (x + y + floors[i][j]))
    for i, x in enumerate((0, 26, 57))
    for j, y in enumerate((0, 33, 61))
)
eps = sum(F(1, 2**i) for i in (155, 163, 151, 257))
total = (
    R * (F(1, 2**148) + F(512, 2**160))
    + F(39, 40) ** 4096
    + S**3 * (R * price + F(64, 2**151) + eps)
)
assert total < F(1, 2**141)
print(
    "Arbitrary root opening with F phases, charged exclusions and conditional L3 exhaustion below 2^-141."
)
