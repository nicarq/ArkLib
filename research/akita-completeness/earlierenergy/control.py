from cmath import exp as cexp
from collections import Counter
from csv import DictReader
from fractions import Fraction as F
from math import exp, factorial, pi

import middle_grid as m
import old_cells as b


def placement():
    s = ["?"] * 30720
    for j in range(256):
        for k, letter in enumerate("LMH"):
            for h in range(16):
                s[j * 48 + 16 * k + h] = letter
    for j in range(110):
        letter = "S" if j < 60 else "E" if j < 65 else "D"
        for i in range(32):
            s[12288 + 32 * j + i] = letter
        for i in range(128):
            s[15808 + 128 * j + i] = "T" if j < 109 else "F"
    start = 15808 + 110 * 128
    for letter, n in (
        ("F", 240),
        ("B", 320),
        ("F", 16),
        ("B", 64),
        ("F", 8),
        ("Z", 184),
    ):
        s[start : start + n] = [letter] * n
        start += n
    assert start == 30720 and "?" not in s
    shapes = []
    for j in range(512):
        row = Counter((s[:16384] + s[29696:])[j::512])
        x = tuple(row[c] for c in "LMHSEDTBFZ")
        assert x == b.shape(j)
        shapes.append(x)
    assert Counter(shapes) == b.SHAPES
    used = set()
    for j in range(128):
        words = set()
        digits = set()
        for u in range(11):
            for x in range(16):
                index = 2048 * u + 16 * j + x
                group, offset = divmod(index, 256)
                word, plane = divmod(group, 11)
                words.add((word, offset))
                digits.add((word, offset, plane))
        assert (
            len(words) == 128 and len(digits) == 176 and not used.intersection(digits)
        )
        used.update(digits)
    assert len(used) == 11 * 2048
    for j in range(256):
        l0 = sum(6 + 2 * r <= j <= 11 + 2 * r for r in range(60))
        extra = 31 * 64 * l0 + 6 * 4 + 31 * 256 * (128 <= j <= 194)
        assert extra <= 10000
    assert 32 * 6144**2 <= 34756**2 and 512 * 64**2 <= 1449**2
    assert (m.RESEARCH / "refs/schedule-catalog.tsv").read_text().splitlines()[
        93
    ].split("\t")[5] == "73231"


def low():
    for d in (2, 4, 8):
        z = 0
        for j in range(d):
            c = max(map(abs, m.cosine(256 * j // d)))
            z += m.exponential(1960 * (c - m.B), 1000 * m.B)[1]
        assert 5 * z < 3 * d * m.B
    assert sum(F(m.B, 2 * m.sini(16 * k)[0]) for k in range(1, 16)) + F(1, 2) < 16
    assert sum(F(m.B**2, 2 * m.sini(16 * k)[0] ** 2) for k in range(1, 16)) < F(426, 10)
    assert b.RAW * F(2**32, b.Q) ** 2048 <= b.DENSITY
    assert F(3, 5) ** 539 < b.LOW


def phase():
    for m0 in range(1, 5):
        for r in range(1, 9):
            f = m.fourier(r, m0)
            a = 0.245 * r * m0 / 2
            for j, x in enumerate(f):
                y = exp(-a) * sum(
                    (a / 2) ** (2 * k + j) / (factorial(k) * factorial(k + j))
                    for k in range(32)
                )
                if j > 0:
                    y *= 2
                assert y - 1e-14 <= x / m.B <= y + 1e-10
    for u in sorted(set(m.ENERGY) | {2 * t for t in m.ENERGY}):
        a, c = m.energy_coeff(u)
        for k, v in zip(m.K, c):
            d = abs(
                sum(
                    cexp(
                        u * ((z + 136) % 256 // 16 - 8) ** 2 / m.T
                        + 2j * pi * k * z / 256
                    )
                    for z in range(256)
                )
                / 128
            )
            assert abs(v / m.B - d) < 1e-9


def table():
    with open(b.HERE / "table.tsv") as src:
        rows = list(DictReader(src, delimiter="\t"))
    assert len(rows) == 481
    last_a = last_h = 0
    for r in rows:
        p = F(r["p"])
        a, h = map(F, (r["a"], r["h"]))
        assert last_a <= a and last_h <= h
        assert b.bounds(p) == (a, h)
        last_a, last_h = a, h
        us = [int(r[k]) for k in ("Ulow", "Umid", "Uhigh", "Ulate")]
        rs = [int(r[k]) for k in ("Rlow", "Rmid", "Rhigh", "Rlate")]
        total_u = 9 * us[0] + 8 * (us[1] + us[2]) + 3 * us[3] + 4 * 6144 + 2 * 14336
        total_r = 9 * rs[0] + 8 * (rs[1] + rs[2]) + 3 * rs[3] + 4 * 34756 + 2 * 103000
        assert h == 296 + F(1465 * total_u, 10**6) and a == F(171 * total_r, 10**6)
    print(
        "Forward placement and E1 pivot counts, low contractions, independent Poisson and digit transforms, 481 column maxima passed."
    )


if __name__ == "__main__":
    assert __debug__
    placement()
    low()
    phase()
    table()
