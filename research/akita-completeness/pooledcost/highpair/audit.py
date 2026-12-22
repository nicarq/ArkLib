from fractions import Fraction as F
from itertools import pairwise, product
from math import comb
from pathlib import Path

from digits import spectrum

import charge
from phases import parameters
from support import D, cos, r4


def curves():
    energy, rx = charge.read()

    def check(data):
        assert data[0] == (0, 0) and data[-1][0] == 1
        slopes = [(b - a) / (q - p) for (p, a), (q, b) in pairwise(data)]
        assert min(slopes) >= 0 and slopes == sorted(slopes, reverse=True)

    for s in (energy, rx):
        for v in s.values():
            check(v)
    for i, j in ["LM", "LH", "MH", "ED", "DT", "ET", "TB", "FB"]:
        pi, pj = rx[i], rx[j]
        s = charge.cross(pi, pj)
        check(s)
        grid = sorted({p for p, _ in pi + pj + s})
        for a, b in pairwise(grid):

            def diff(x, s=s, pi=pi, pj=pj):
                return charge.ev(s, x) ** 2 - charge.ev(pi, x) * charge.ev(pj, x)

            y0, y1, ym = diff(a), diff(b), diff((a + b) / 2)
            assert min(y0, y1) >= 0
            A = 2 * (y0 + y1 - 2 * ym)
            B = y1 - y0 - A
            if A > 0 and -2 * A < B < 0:
                assert 4 * A * y0 >= B**2
    print("concave profiles and geometric products checked on every interval")


def hypergeom():
    raw = [F(comb(31, i), comb(127, i)) for i in range(1, 5)]
    a, b, c, d = raw
    for seq in [
        [1] + [0] * 126,
        [(-1) ** i for i in range(127)],
        [(17 * i + 1) ** 2 % 37 for i in range(127)],
    ]:
        arr = [127 * x - sum(seq) for x in seq]
        dp = [[0] * 5 for _ in range(32)]
        dp[0][0] = 1
        for v in arr:
            for k in range(31, 0, -1):
                for j in range(5):
                    dp[k][j] += sum(
                        comb(j, i) * dp[k - 1][i] * v ** (j - i) for i in range(j + 1)
                    )
        m = [F(t, comb(127, 31)) for t in dp[-1]]
        s2, s3, s4 = [sum(u**i for u in arr) for i in (2, 3, 4)]
        assert m == [
            1,
            0,
            (a - b) * s2,
            (a - 3 * b + 2 * c) * s3,
            (a - 7 * b + 12 * c - 6 * d) * s4 + 3 * (b - 2 * c + d) * s2**2,
        ]
    print("uniform 31-subset moments match direct dynamic programming on three arrays")


def waveform():
    for k in [0, 5]:
        c, b, s = parameters(k)
        assert b > 0
        if k == 5:
            assert s < F(10687, 1000)
        for x, y, h in product(range(-8, 8), repeat=3):
            z = x + 16 * y + 256 * h
            assert 126976 * h * h <= 3 * z * z + 83776
            assert spectrum.digits(z) == (x, y) and h == (z + 136) // 256
            assert abs(z) >= 16 * abs(y) - 8 and abs(z) >= 256 * abs(h) - 136
            low = F(c * z * z, 10**7) + b
            if k:
                for freq, m in ((2, 46286), (4, 2058), (5, 4894)):
                    low += F(m * cos(2 * freq * (z - 125))[0], D * 10**5)
            assert h**2 <= low
    print("all 4096 valid triples covered on both branches")


def direct_layout():
    out = [""] * (30 * 1024)
    for j in range(256):
        for plane in range(3):
            for k in range(16):
                out[(3 * j + plane) * 16 + k] = "LMH"[plane]
    for row in range(110):
        for k in range(32):
            out[12288 + row * 32 + k] = "D" if 66 <= row <= 108 else "E"
        for k in range(128):
            out[15808 + row * 128 + k] = "T" if row < 109 else "F"
    for lo, hi, x in (
        (192, 432, "F"),
        (432, 752, "B"),
        (752, 768, "F"),
        (768, 832, "B"),
        (832, 840, "F"),
        (840, 1024, "Z"),
    ):
        for k in range(lo, hi):
            out[29696 + k] = x
    assert all(out)
    for j in range(512):
        r = 171 * (j - 2) % 512
        assert (3 * r + 2) % 512 == j
        cells = out[r::512]
        assert "".join(cells[24:]) == charge.layout(r)
        assert max(cells[i::2].count("T") for i in [0, 1]) <= 14
        pairs = list(zip(cells[:24:2], cells[1:24:2]))
        for a, b in ((194, 237), (237, 194)):

            def calc(p, a=a, b=b):
                coef = {"L": 12056, "M": 8563, "H": 981}
                return sum((a * coef[t] + b * coef[w]) ** 2 for t, w in p)

            assert calc(pairs) == calc(zip("LMH" * 4, "HLM" * 4))
    print("all 512 forward layouts, side counts and signed plane pairing costs checked")


def joint():
    import csv

    with open("curve.csv") as f:
        out = {
            int(row["center"]): F(int(row["thousandth_upper"]), 1000)
            for row in csv.DictReader(f)
        }
    assert sorted(out) == charge.centers
    assert all(
        out[x] >= out[y] and out[y] + (y - x) >= out[x]
        for x, y in zip(charge.centers, charge.centers[1:])
    )
    assert out[900] <= F(332684, 1000) and out[966] <= F(315276, 1000)
    rows = [
        line.split()
        for line in Path("charge.log").read_text().splitlines()
        if line.startswith("layout 900 ")
    ]
    assert len(rows) == 7 and [int(x[3]) for x in rows] == [64, 240, 24, 88, 16, 16, 64]
    assert all(
        int(x[4]) <= u for x, u in zip(rows, [3367, 3426, 3717, 3403, 3483, 3334, 3252])
    )
    assert sum(int(x[3]) * F(int(x[4]), 10) ** 4 for x in rows) <= 512 * 334**4
    first = F(1003291, 10**6)
    all_three = F(1009, 1000)
    one = (1 - F(32792826, 10**10)) * (1 - F(15, 10**10))
    assert first * one >= 1 and all_three * one * (1 - F(47198061, 10**10)) >= 1
    for c, target, t2 in [(900, 334, 334), (966, 316, 317)]:
        assert out[c] ** 4 * first <= target**4 and out[c] ** 4 * all_three <= t2**4
        print(
            c,
            "raw, reached, all three selected upper",
            float(out[c]),
            float(r4(out[c] ** 4 * first)),
            float(r4(out[c] ** 4 * all_three)),
        )


if __name__ == "__main__":
    curves()
    hypergeom()
    waveform()
    direct_layout()
    joint()
