import json
from fractions import Fraction as F

from nanchor import J, locharge, tangents
from nanchored import K, knots, powceil, slopes
from ngradetail import events

assert __debug__
assert F(J, J - 102296) < F(17, 5) ** 2
assert F(31 * 8 * 114**2 * 65 * 16, 256**2) < 51148
assert min(tangents())[0] > 0
for g in (5, 6, 7):
    a = F(8, g)
    v = F(1, F(1, 102296) + (a - 1) / J)
    assert locharge(g) <= v < locharge(g) + 1
    for n in (0, 1, 100, 1 << 360, (1 << K) - 1, 1 << K, 1 << 1024):
        h = powceil(n, 8, g)
        assert h**g << (8 * K) >= n**8 << (g * K)
        assert n == 0 or (h - 1) ** g << (8 * K) < n**8 << (g * K)
for side, r in (
    (29, 1),
    (23, 2),
    (23, 4),
    (23, 6),
    (23, 8),
    (23, 12),
    (29, 2),
    (29, 4),
    (29, 10),
):
    with open(f"nanc{side}-{r}.json") as f:
        x, y, z = json.load(f)
    with open(f"npow{side}-{r}.json") as f:
        a, b, c = json.load(f)
    assert x == a and y == b and len(x) == 512
    for n in knots:
        for xx, yy in zip(z[str(n)], c[str(n)], strict=True):
            for i in range(6):
                assert all(0 < j <= k for j, k in zip(xx[i], yy[i], strict=True))
for b in events:
    for g in (5, 6, 7):
        with open(f"nanchored-{b}-{g}.json") as f:
            z = json.load(f)
        assert list(map(int, z)) == list(knots)
        for y in z.values():
            assert len(y) == len(slopes) and y == sorted(y)
        print(b, g, *(z[str(n)][5] for n in (15000, 19000, 25000)))
