import ast
import itertools
import sys
from fractions import Fraction as F
from pathlib import Path

from certificate import (
    absolute,
    baseline,
    blocks,
    cells,
    centers,
    coefficients,
    den,
    grid,
    halves,
    m,
    prices,
    residual,
    unsplit,
    whole,
)

root = Path(sys.argv[2])


def literal(path, name):
    tree = ast.parse((root / path).read_text())
    (target,) = [
        e.value
        for e in tree.body
        if isinstance(e, ast.Assign)
        and isinstance(e.targets[0], ast.Name)
        and e.targets[0].id == name
    ]
    return ast.literal_eval(target)


assert coefficients == literal("collective/mixture.py", "COEFFICIENTS")
assert blocks == literal("halfrows/prices140.py", "BLOCKS")
assert m == tuple(x[2] for x in literal("directl3/images.py", "BANDS"))
table = (root / "collective/mixture.log").read_text().splitlines()
assert centers == tuple(tuple(map(int, line.split()[-3:])) for line in table[1:5])

chunk = 65
x = 1 << (8 * chunk)
word = sum(x ** (v * v) for v in range(-8, 8))
double = sum(x ** (2 * v * v) for v in range(-8, 8))
half = word**16 * double**48
for generating, reference in [(half, halves), (half * half, grid)]:
    data = generating.to_bytes(len(reference) * chunk, "little")
    assert [
        int.from_bytes(data[j : j + chunk], "little")
        for j in range(0, len(data), chunk)
    ] == reference
print("both histograms equal the generating-function powers")

origin = []
peaks = []
for i, p in enumerate(prices):
    a, b, c = centers[i]
    v0, v1, v2, v3, v4 = coefficients[i]
    q = []
    for t in range(14337):
        u = t - 4816
        q.append(
            (((v4 * u + 400 * v3) * u + 400**2 * v2) * u + 400**3 * v1) * u
            + 400**4 * (v0 - c * 1000)
        )
    assert all(q[t] + c * den >= p[t] * den for t in range(14337))
    start = max(q[0], 0)
    origin.append(start)
    for include_halves in (True, False):
        slope = F(0)
        best = (F(0), 0, 0)
        for total in range(1, 14336 * m[i] + 1):
            if total <= 14336:
                slope = max(
                    slope, F(p[total] - a, total), F(q[total] - start, den * total)
                )
                if include_halves and total <= 7168:
                    slope = max(slope, F(p[total * 2] - b + 1, 2 * total))
            for n in (m[i], 1):
                if total > 14336 * n:
                    continue
                available = n * (p[total // n] - p[0])
                if available:
                    best = max(best, (slope * total / available, total, n))
                else:
                    assert slope == 0
        peaks.append(best)
assert max(peaks[::2])[0] == absolute
assert max(peaks[1::2])[0] == unsplit
print("forward maxima agree with reverse minima", max(peaks[::2]), max(peaks[1::2]))

value = 0
plans = 0
for b in range(30):
    choices = []
    for top in itertools.combinations(range(10), whole[b]):
        left = set(range(10)) - set(top)
        for split in itertools.combinations(left, int(b in blocks)):
            other = left - set(split)
            assert len(other) == residual[b]
            choices.append(
                sum(origin[cells[80 * b + 8 * j + t]] for j in other for t in range(8))
            )
    value += max(choices)
    plans += len(choices)
assert F(value, den) == baseline
print("blockwise assignment count", plans, "maximum offset", baseline)
