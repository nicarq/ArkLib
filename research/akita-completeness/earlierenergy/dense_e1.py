import sys
from fractions import Fraction as F
from functools import cache
from math import ceil, comb, factorial

import old_cells as base
from middle_grid import RESEARCH, B, cosine, up

sys.path.insert(0, str(RESEARCH / "excess"))
from digit_bound import batches


def mass(d):
    h = 16**d
    p = 16 * h
    total = B // 2 + 9 * B * (h == 1)
    used = 0
    for first, n in batches(p):
        if first % 16 == 0:
            continue
        last = first + 16 * (n - 1)
        dist = min(99 * first % p, (-99 * first) % p) + 99 * (last - first)
        a, b = 333 * first, 106 * p
        den = a * (5040 * b**6 - 840 * a * a * b**4 + 42 * a**4 * b * b - a**6)
        if 2 * dist >= p:
            sin = B
        else:
            u, v = 355 * dist, 113 * p
            sin = min(
                B, up(B * u * (120 * v**4 - 20 * u * u * v * v + u**4), 120 * v**5)
            )
        total += up(n * (B + 17 * sin) * 5040 * b**7, h * den)
        used += n
    assert 2 * used + (h == 1) == 15 * h
    return up(total, B)


@cache
def angle_sums():
    row = []
    for d in range(1, 128, 2):
        for a in range(32):
            y = [cosine(2 * i * d - 16 * a) for i in range(128)]
            w = [y[i] for i in (*range(16), *range(64, 80))]
            for i in range(16):
                for j in range(1, 4):
                    x, u = y[i + 16 * j]
                    z, v = y[i + 64 + 16 * (4 - j)]
                    w.extend(((x - v, u - z), (x + z, u + v)))
            row.append(
                (
                    max(-sum(l for l, h in w), sum(h for l, h in w)),
                    sum(max(-l, h) for l, h in w),
                )
            )
    return [
        (
            F(sum(a ** (2 * j) for a, b in row), len(row) * (2 * B) ** (2 * j)),
            F(sum(b ** (2 * j) for a, b in row), len(row) * B ** (2 * j)),
        )
        for j in range(10)
    ]


@cache
def projections(limit):
    sums = angle_sums()
    out = []
    for m in range(2, 10):
        g = sum(
            comb(2 * m, 2 * j)
            * sums[m - j][0]
            * (factorial(2 * j) // (2**j * factorial(j)))
            * 2380**j
            for j in range(m + 1)
        )
        err = F(11, base.Q**4) * limit ** (2 * m) * sums[m][1]
        out.append((m, base.DENSITY * F(4**m, comb(2 * m, m)) * (g + err)))
    return out


def cells(p):
    p = F(p)
    c = list(base.cells(p))
    u, r = c[5]
    good = min(base.root(y * u ** (m - 2) / p, 2 * m - 2) for m, y in projections(500))
    c[5] = (u, min(r, good + ceil(base.RANKFAIL * base.PEAK / p)))
    return tuple(c)


def bounds(p):
    c = cells(p)
    return tuple(map(max, zip(*(base.subtotal(c, row) for row in base.SHAPES))))


if __name__ == "__main__":
    masses = [mass(d) for d in range(8)]
    print("Digit Fourier mass ceilings", masses)
    assert max(masses) <= 500
    for k in range(13):
        p = F(1, 10**k)
        print(p, *map(float, bounds(p)), cells(p)[5])
    with open(sys.argv[1], "w") as out:
        print("p", "a", "h", "Ulate", "Rlate", sep="\t", file=out)
        grid = [F(j, 16 << k) for k in range(60) for j in range(16, 8, -1)] + [
            F(1, 2**60)
        ]
        for p in grid:
            print(p, *bounds(p), *cells(p)[5], sep="\t", file=out)
