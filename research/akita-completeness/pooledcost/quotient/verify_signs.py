from itertools import combinations_with_replacement
from math import comb
from counts import histogram
import json

checked = 0
for n in range(14):
    for x in combinations_with_replacement(range(1, 5), n):
        lengths = tuple(x.count(a) for a in range(1, 5))
        poly = [1] + [0] * 15
        for a, k in enumerate(lengths, 1):
            old = poly
            poly = [
                sum(old[(z - (k - 2 * t) * a) % 16] * comb(k, t) for t in range(k + 1))
                for z in range(16)
            ]
        assert sum(poly) == 2**n
        assert tuple(poly) == histogram(*lengths)
        assert all(poly[i] == poly[-i] for i in range(16))
        checked += 1
print("signed multiplicity vectors", checked)


def digit(x):
    return ((x + 8) % 16 - 8) ** 2


with open("hinges.json") as f:
    rows = json.load(f)
for k in range(9):
    t = 224 * k**2
    row = rows[str(t)]
    assert len(row) == 33
    assert row[0] == 14336 - t
    assert all(row[i] >= row[i + 1] >= 0 for i in range(32))
    assert all(
        sum(max(0, digit(x + j) - k**2) for j in (0, 8)) <= 64 - k**2 for x in range(16)
    )
print("all nine hinge knots and paired offsets checked")
