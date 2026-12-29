"""Pre-opening and post-opening prices using the upper-frequency comparison."""

import csv
from functools import cache
from hashlib import sha256
from pathlib import Path

from before_point import RES, exp_price, price_using
from tiles import COUNTS, DIGIT_MEAN, UNIT, Q

HERE = Path(__file__).resolve().parent
data = (HERE / "conditional.txt").read_bytes()
assert (
    sha256(data).hexdigest()
    == "aceb3aee022d8751f32dff41bf7ed16315d4557782348d2677bceb99c2b4defc"
)
TABLE = [int(row.split()[1]) for row in data.splitlines()]
assert all(int(row.split()[0]) == j * 50 for j, row in enumerate(data.splitlines()))
assert sorted(TABLE) == TABLE and TABLE[-1] == 512 * UNIT
PARAMS = [(8, 40), (32, 21), (64, 14), (128, 10), (512, 6)]


@cache
def weights(a):
    return [exp_price(v, a) for v in TABLE]


@cache
def charge(a, n, H):
    return price_using(n, H, weights(a))


def raw(a, n, v):
    return charge(a, n, 50 * ((v + 49) // 50))


def worst(j):
    return 14336 * int(j < 240) + 224 * int(80 <= j < 272) + DIGIT_MEAN * COUNTS[j]


def bill(a, row, loss=0):
    return sum(raw(a, n, h + 128 * loss) for n, h in zip(COUNTS, row, strict=True))


def budget(g, a):
    return (Q(39, 40) * g * a - 146) * (512 // g) * RES // 1


def fixed(g, a):
    lim = budget(g, a)

    def score(z):
        return bill(a, [z + worst(j) for j in range(512)])

    lo, hi = 0, 1000
    assert score(50 * lo) <= lim < score(50 * hi)
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if score(50 * mid) <= lim:
            lo = mid
        else:
            hi = mid
    return 50 * lo, score(50 * lo)


def inputs(name, known):
    rows = []
    with (HERE / (name + ("" if known else "_z") + ".csv")).open() as f:
        for r in csv.reader(f):
            values = list(map(int, r[2:]))
            rows.append([v + (0 if known else worst(j)) for j, v in enumerate(values)])
    assert len(rows) == 48 and all(len(x) == 512 for x in rows)
    return rows


def max_bills(g, a, rows):
    losses = (0, 4, 8, 12, 16, 20, 24, 28, 32)
    return [(d, max(bill(a, h, d) for h in rows)) for d in losses]


def check():
    assert __debug__
    rho = Q(1001, 1000)
    assert Q(2**32, 2**32 - 99) ** (300 * 128) < rho
    error = rho * (Q(1, 2**148) + Q(512, 2**160) + Q(1, 2**146))
    assert error < Q(1, 2**145)
    assert error + Q(39, 40) ** 4096 < Q(1, 2**144)
    for g, a in PARAMS:
        b = budget(g, a)
        assert Q(b, RES) / (512 // g) - g * a * Q(39, 40) <= -146
        count = max(sum(COUNTS[i : i + g]) // 8 for i in range(0, 512, g))
        print("g", g, "max polys", count, "tilt", a, "budget", b, "/128")
        if g != 8:
            print("worst opening, fixed z / actual bill", fixed(g, a))
        for name in ("first", "second"):
            rows = inputs(name, g == 8)
            values = max_bills(g, a, rows)
            assert values[0][1] <= b
            d, used = max(x for x in values if x[1] <= b)
            print(name, values[0], "last passing d, bill", d, used)


if __name__ == "__main__":
    check()
