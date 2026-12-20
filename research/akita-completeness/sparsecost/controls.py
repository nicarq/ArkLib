from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import comb

from sparse_layout import high, layouts, placements

q = 2**32 - 99
h = 2 * 30**3
count = comb(128, 4) * ((2 * h + 1) ** 4 - 1) // 2
point = 12 * F(count, q**4)
rank = 8 * comb(128, 4) * F(5 * 8**10, q) ** 128 / 5**153
assert rank < F(1, 2**280)
assert {(256 * r - 16768) % 11 for r in range(96, 107)} == set(range(11))
assert all(
    len(
        {
            (2048 * u + 16 * j + l) // 2816 * 256 + (16 * j + l) % 256
            for u in range(11)
            for l in range(16)
        }
    )
    == 128
    for j in range(128)
)
print(
    "block 15 selected point and rank ppb", float(10**9 * F(251, 250) * (point + rank))
)


def distance(a, b):
    return min((a - b) % 8, (b - a) % 8)


for triple in combinations(range(8), 3):
    assert 1 in Counter(distance(a, b) for a, b in combinations(triple, 2)).values()
assert 16 * 32**4 < q
m = [1, 0, F(1513, 4), 5151, F(3312630625, 10000)]
for r in range(1, 5):
    m[r] += F(198, q) * F(85, 2) ** r
upper = [
    0,
    F(1, 1000),
    4 * 56**2 * 380,
    4 * 56**3 * 5154,
    56**4 * (4 * 331600 + 36 * 380**2),
]
vals = [1, 0, 0, 0, 0]
for n in range(1, 5):
    vals = [
        sum(comb(r, j) * m[j] * vals[r - j] for j in range(r + 1)) for r in range(5)
    ]
    assert all(
        56**r * vals[r] + F(9 * (224 * 1200) ** r, q**4) < upper[r] for r in range(1, 5)
    )
print("fallback upper four moments", *upper[1:])


def check(e0, rs):
    live = set(rs) | set(range(60 if e0 else 65, 110))
    active = set(range(12288)) | set(range(29888, 30720))
    for r in live:
        active.update(range(12288 + 32 * r, 12320 + 32 * r))
        active.update(range(15808 + 128 * r, 15936 + 128 * r))
    inactive = tuple(
        b
        for b in range(30)
        if not active.intersection(range(1024 * b, 1024 * b + 1024))
    )
    for v in range(512):
        cells = Counter()
        for x in range(v, 30720, 512):
            if x not in active or 24 * 1024 <= x < 29 * 1024:
                continue
            if x < 12288:
                cells[x // 16 % 3] += 1
            elif x < 15808:
                cells[5 if x >= 12288 + 32 * 65 else 8] += 1
            elif x < 29760:
                cells[6] += 1
            elif 30128 <= x < 30448 or 30464 <= x < 30528:
                cells[7] += 1
            elif x < 30536:
                cells[8] += 1
        assert tuple(cells[k] for k in range(10)) == high(v, e0, rs)
    return inactive


for e0 in (False, True):
    cases = layouts(e0)
    assert sorted(j for _, _, ids in cases for j in ids) == list(range(2560))
    for (rs, jj), (zero, shape, indices) in zip(
        placements().items(), cases, strict=True
    ):
        assert jj == indices and sum(shape.values()) == 512
        assert check(e0, rs) == zero
    print(
        "allow E0",
        e0,
        "profiles",
        len(cases),
        "zero counts",
        sorted({len(z) for z, _, _ in cases}),
    )
vals = [1, 0, 0, 0, 0]
for w in [1] * 32 + [2] * 96:
    vals = [
        sum(comb(r, j) * m[j] * w**j * vals[r - j] for j in range(r + 1))
        for r in range(5)
    ]
assert all(
    vals[r] + F(9 * (224 * 1200) ** r, q**4) < u
    for r, u in enumerate((0, F(1, 1000), 157353, 4300000, 3 * 157353**2))
    if r
)
print("ordinary opening moment bounds", *(float(v) for v in vals))
assert F(503, 1000) ** 2 >= F(201, 800)
assert (
    4 * F(198, q) * F(85, 2) ** 3
    + 36 * m[1] * m[2]
    + 24 * m[1] ** 3
    + F(9 * (224 * 1200) ** 3, q**4 * 56**3)
    < 4
)
print("positive deviation factor and padded cubic error checked")
