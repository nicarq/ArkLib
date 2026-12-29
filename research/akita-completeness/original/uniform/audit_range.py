import csv
import sys
from fractions import Fraction as Q
from math import comb
from pathlib import Path

if not __debug__:
    raise ValueError("enable assertions")


D = 128
W = 31
F = 2**49
P = 2**60
L = 1984
N = comb(128, 31) * 2**31
assert -(-N // 2**69) == 1773601735719173181
assert (
    max(
        comb(n, j) * 2**j // 2 ** max(n - 120, 0)
        for n in range(1, 129)
        for j in range(min(n, 31) + 1)
    )
    < 2**127
)
assert N // 2**9 < 2**121
assert F + 2**38 * L**2 < 2**61
assert P * 2**61 < 2**127
assert 2000 * 128 * 2**61 + 577 * 128 * 2**61 < 2**127
assert 128 * 2 * (F // 2) < 2**63
margin = Q(".464") / Q("16.5") - Q(1, 40) / Q(".9927")
assert margin > Q(".002937")
print("Maximum allowable range cost", float(margin))
data = []
for path in map(Path, sys.argv[1:]):
    if path.suffix == ".csv":
        with path.with_name(path.name.replace("_range.csv", ".csv")).open() as handle:
            hashes = {name: digest for name, digest, _ in csv.reader(handle)}
        assert len(hashes) == 48
        with path.open() as handle:
            for key, digest, energy, *xs in csv.reader(handle):
                assert hashes.pop(key) == digest
                assert len(xs) == 6 and 31 * int(energy) <= 1457283367
                data.append((int(energy), [Q(int(v), 2**42) for v in xs], key))
        assert not hashes
    else:
        with path.open() as handle:
            for line in handle:
                energy, *xs, key = line.split(maxsplit=7)
                assert len(xs) == 6
                bounds = [Q(int(v), 2**42) for v in xs]
                if Path(key).name.startswith("num"):
                    print(key.strip(), energy, float(bounds[0]))
                else:
                    data.append((int(energy), bounds, key))
if data:
    print("Sources", len(data))
    for k in range(6):
        mx = max(r[k] for _, r, _ in data)
        print(
            "factor",
            100 + 2 * k,
            "maximum cost",
            float(mx),
            "pass",
            sum(r[k] <= Q(".002937") for _, r, _ in data),
        )
    print("scaled to mean threshold")

    def idx(e):
        return next(k for k in range(6) if e * (100 + 2 * k) * 31 >= 1457283367 * 100)

    print("max", float(max(r[idx(e)] for e, r, _ in data)))
    assert all(r[idx(e)] < margin for e, r, _ in data)
