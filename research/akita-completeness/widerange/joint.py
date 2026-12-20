from fractions import Fraction as F
from itertools import combinations, product

q = 2**32 - 99
for w in (43, 53, 85, 88, 107):
    mn = 256
    maxrows = 0
    for i in range(2560):
        j = min(i + w, 2560)
        R = range(6 * i // 256, (6 * j - 1) // 256 + 1)
        maxrows = max(maxrows, len(R))
        assert len(R) <= 4 and len({r % 4 for r in R}) == len(R)
        assert len(set(range(32)) - set(R)) and len(set(range(32, 60)) - set(R))
        a, b = max(0, min(256, i) - 128), max(0, 256 - max(128, j))
        mn = min(mn, max(a, b))
        assert max(a, b) >= 11
        assert max(i, 256 - j) >= 22
    print(w, mn, maxrows, 50 + (6 * w + 255) // 256)
for c in range(256):
    E = [r for r in range(110) if 15360 <= 256 * r + c < 16768]
    suffix = [r for r in range(110) if 28032 <= 256 * r + c < 28099]
    X = [
        divmod(256 * r + c - 16768, 11)
        for r in range(110)
        if 16768 <= 256 * r + c < 28032
    ]
    assert len(E) + len(suffix) <= 6 and len(X) == 44
    for u in range(11):
        labels = [i for i, d in X if d == u]
        assert len(labels) == 4 and len({i % 16 for i in labels}) == 1
for r in range(65, 109):
    for start in range(128, 246):
        assert {(r * 256 + j - 16768) % 11 for j in range(start, start + 11)} == set(
            range(11)
        )
for r in range(60, 65):
    for start in range(235):
        assert {(r * 256 + j - 15360) % 22 for j in range(start, start + 22)} == set(
            range(22)
        )
row = lambda b, w: (1024 * b + w - 15808) // 128
for v in range(512):
    ten = [row(b, w) for b, w in product(range(24, 29), (v, v + 512))]
    assert min(ten) >= 68 and max(ten) <= 108 and len({r % 11 for r in ten}) == 10
    for w in (v, v + 512):
        six = [row(b, w) for b in range(23, 29)]
        assert min(six) >= 60 and len({r % 11 for r in six}) == 6
    u = (v - 171) % 512
    assert any(
        len({row(b, w) % 11 for b, w in product(pair, (v, v + 512, u, u + 512))}) == 8
        for pair in combinations(range(24, 29), 2)
    )
assert 2 * (2048 * 10 + 44) * 2**380 < 3**256
assert F(251, 250) * F(2**32, q) ** (2048 + 6 * 128) < F(201, 200)
print(
    "periods dividing 16, late minor and 44 singleton comparisons, raw loss below 2^-380"
)
