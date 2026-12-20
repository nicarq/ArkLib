from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
import json
from math import comb
from pathlib import Path
from sys import argv

Q = 2**32 - 99
SELECT = F(251, 250)
C = [43 * r + 5 for r in range(60)]
J = [6 * c % 256 for c in C]
SPECIAL = [112, 312, 504, 704, 904]
OPEN = [154, 173, 181, 200, 219]


def plan(root):
    data = json.loads((root / "witness/input/fp32_dense.aks").read_text())
    (route,) = [
        row["schedule"]
        for row in data["rows"]
        if row["schedule"]["root"]["input_witness_len"] == 2**30
    ]
    layers = [route["root"]] + route["recursive_folds"][:2]
    g = [layer["params"]["groups"]["entries"][0] for layer in layers]
    assert [x["profile"]["blocks"]["live_blocks"] for x in g] == [1024, 110, 30]
    assert [x["profile"]["inner"]["matrix"]["input_width"] for x in g] == [
        2560,
        256,
        1024,
    ]
    assert g[0]["profile"]["inner"]["digits"] == {"log_basis": 7, "num_digits": 5}
    assert [x["opening"]["num_digits_fold"] for x in g] == [6, 3, 3]
    assert [x["opening"]["log_basis_open"] for x in g[:2]] == [3, 4]
    assert [x["opening"]["num_digits_open"] for x in g[:2]] == [11, 8]
    assert g[0]["opening"]["fold_challenge_config"] == {
        "count_pm1": 31,
        "count_pm2": 10,
    }
    assert (
        g[0]["opening"]["opening_method"]["SubringCoefficientPacking"][
            "challenge_subring_dimension"
        ]
        == 64
    )
    assert (comb(64, 31) * comb(33, 10) * 2**41).bit_length() - 1 == 128
    assert 1024 * 512 * 2048 == 2**30
    assert 1024 * 51 * 64 < Q // 2 and 2 * 127**2 < Q
    assert 1024 * 256 * 11 + 2560 * 2048 * 6 == 16768 * 2048
    print("matched root digits, unfiltered mask size and three layouts")


def identity():
    t = {r - 32: C[r] for r in range(33, 60)}
    free = (j for j in range(1408, 2560) if j not in C)
    for i in [0, *range(28, 1024)]:
        t[i] = next(free)
    return t


def example():
    t = identity()
    assert (
        len(set(t.values())) == 1024
        and min(t.values()) >= 1408
        and max(t.values()) < 2560
    )
    digits = set()
    for i, j in t.items():
        digits.add((i, j, 0))
    for r, j in enumerate(C):
        for k in range(4):
            digits.add((0, j, 32 * ((4 * r + k) % 64) + 4 + k))
    for i in SPECIAL:
        digits.add((i, 0, 0))
    assert len(digits) == 1024 + 240 + 5
    raw = defaultdict(int)
    for i, j, e in digits:
        assert 0 <= e < 2048 and 0 <= j < 2560 and 0 <= i < 1024
        raw[i, j // 5, e] += 128 ** (j % 5)
    recovered = set()
    for (i, b, e), x in raw.items():
        assert 0 < x <= 128**4 < Q // 2
        for h in range(5):
            digit = (x + 64) % 128 - 64
            if digit:
                assert digit == 1
                recovered.add((i, 5 * b + h, e))
            x = (x - digit) // 128
        assert not x
    assert recovered == digits
    col = defaultdict(list)
    for i, j, e in digits:
        col[j].append((i, e))
    assert col[t[0]] == [(0, 0)]
    for i in range(1, 1024):
        assert [(a, e) for a, e in col[t[i]] if a] == [(i, 0)]
    openings = defaultdict(list)
    for (i, b, e), x in raw.items():
        if b == 0 and e % 32 == 0:
            assert x == 1 and e == 0
            y = 15360 + (11 * i) // 8
            openings[divmod(y, 256)].append((i, 11 * i % 8))
    assert dict(openings) == {
        (60 + h, j): [(SPECIAL[h], 0)] for h, j in enumerate(OPEN)
    }
    assert len(set(OPEN + J)) == 65 and max(J) < min(OPEN)
    assert J == [30 + 2 * r for r in range(60)]
    for r, j in enumerate(C):
        assert divmod(6 * j, 256) == (r, J[r]) and J[r] + 5 < 256
        assert sorted(e % 32 for i, e in col[j] if not i) == [4, 5, 6, 7]
        if r < 33:
            assert len(col[j]) == 4
        else:
            assert [(i, e) for i, e in col[j] if i] == [(r - 32, 0)]
            assert [(b, e) for i, b, e in digits if i == r - 32] == [(j, 0)]
    assert 6 * 1408 == 33 * 256
    for j, entries in col.items():
        lanes = [e % 32 for _, e in entries]
        assert max(lanes) < 16
        if j != 0:
            assert len(set(lanes)) == len(lanes)
        else:
            assert lanes == [0] * 5
    for r in range(33):
        for j in OPEN + J:
            c, u = divmod(256 * r + j, 6)
            if c in col:
                assert c == C[r] or u > 0
    for r in range(33, 60):
        hits = [
            (x, j)
            for x in range(r + 1)
            for j in OPEN + J[: r + 1]
            if (256 * x + j) // 6 == C[r]
        ]
        assert hits == [(r, J[r])]
    assert all(j - 1 not in J for j in J)
    assert all(t[i] not in C for i in [0, *range(28, 1024)])
    print("tail rows", len(t), "first singleton", t[0], "nonzero raw words", len(raw))
    print("E0 pivots", OPEN, "response pivots", J[0], J[-1], "step", J[1] - J[0])
    print(
        "response magnitudes at most", 2 * len(SPECIAL), "and away from column zero", 2
    )
    assert 2 * len(SPECIAL) <= 3 * (8**6 - 1) // 7


def late():
    full = defaultdict(list)
    seen = set()
    pool = [(16768 + 11 * i, 16768 + 11 * (i + 1)) for i in range(1024)]
    margins = []
    for r in range(65, 109):
        begin, end = 256 * r, 256 * (r + 1)
        touching = {i for i, (a, b) in enumerate(pool) if a < end and begin < b}
        for i in touching:
            a, b = pool[i]
            if begin <= a and b <= end:
                assert i not in seen
                full[r].append(i)
        seen.update(touching)
        assert len(full[r]) >= (11 if r == 65 else 22)
        margins.append(64 * len(full[r]) - 6 * r)
        assert 2 * len(full[r]) <= 46
    assert len(full) == 44 and min(margins) == 314
    assert F(2**32, Q) ** (46 * 1024) < 2
    print("whole labels", len(full[65]), min(len(full[r]) for r in range(66, 109, 1)))
    print("minimum exponent before rounding", min(margins) * 1024)


def prices():
    summaries = {
        (sum(x), sum(a * b for a, b in zip(x, range(-2, 3))))
        for x in product(range(-2, 3), repeat=5)
    }
    assert len(summaries) == 341
    late = 88 * F(1, 2**1023)
    assert SELECT * (120 * F(341**64, 2**640) + late) < F(1, 2**94)
    assert SELECT * (54 * F(1, 2**128) + late) < F(1, 2**122)
    print("selected failure below 2^-94, example below 2^-122")


def positions():
    start = (256 * 2048 * 3 + 110 * 512 * 8) // 128
    assert start == 15808
    stats = Counter()
    for j in range(512):
        hit = []
        locations, all_digits = set(), set()
        for b, d, k in product(range(16, 29), range(3), range(2)):
            x = b * 1024 + (pow(3, -1, 512) * (j - d)) % 512 + 512 * k
            row, cell = divmod(x - start, 128)
            assert 0 <= row < 109
            group, p = divmod(cell, 16)
            plane, side = divmod(p, 2)
            if b != 23 and row == 60:
                assert b == 22 and k == 1 and pow(3, -1, 512) * (j - d) % 512 >= 448
                hit.append(d)
            if b != 23 and row != 60:
                assert row < 60 or row >= 68
            if d < 2:
                locations.add((row, group, side))
            all_digits.add((row, group, side, plane))
        assert hit == [d for d in range(3) if 171 * (j - d) % 512 >= 448]
        stats[tuple(hit)] += 1
        assert len(locations) == 52 and len(all_digits) == 78
    assert stats == {(): 320, (0,): 64, (1,): 64, (2,): 64}
    print("without block 23, row 60 hits", dict(sorted(stats.items())))
    assert SELECT * F(2**32, Q) ** (128 * 56) < F(201, 200)
    print("512 columns with 52 disjoint low and middle word sets and 78 digit cells")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    root = Path(argv[1]) if len(argv) > 1 else Path(__file__).resolve().parents[1]
    plan(root)
    example()
    late()
    prices()
    positions()
