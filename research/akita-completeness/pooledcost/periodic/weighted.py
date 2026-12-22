from fractions import Fraction as F
from math import isqrt, ceil
import sys
import evaluator as e

sys.path.insert(0, str(e.src / "earlierenergy"))
import middle_grid as k

B = k.B
D = F(201, 200)
Q = 2**32 - 99


def upper_root(x):
    return isqrt(x.numerator // x.denominator) + 1


def coeff(n):
    vals = [(2 * x * x - 43) ** n for x in range(-8, 8)]
    out = []
    for freq in k.K:
        lo = hi = 0
        for x, val in enumerate(vals, -8):
            a, b = k.cosine(32 * x * freq)
            lo += min(a * val, b * val)
            hi += max(a * val, b * val)
        out.append(
            k.up(
                2 * max(-lo, hi) * max(map(abs, k.sini(16 * freq))),
                2**n * 256 * k.sini(freq)[0],
            )
        )
    return out


def digitbounds():
    c1, c2 = coeff(1), coeff(2)
    joint = []
    for n, r, row in k.kernels():
        if n > 2:
            break
        a = F(sum(x * y for x, y in zip(c1, row)), B**2)
        if n == 1:
            mu = 224 * a * D
            diag = 416 * (F(1513, 4) + D * F(sum(x * y for x, y in zip(c2, row)), B**2))
        else:
            joint.append((224**2 - 416) * a * a * D)
    var = diag + max(joint)
    print("middle", float(mu), float(diag), list(map(float, joint)), upper_root(var))
    return ceil(mu), upper_root(var)


def check_moments():
    q = Q
    assert F(251, 250) * F(2**32, q) ** 2048 < D
    assert F(224 * 1200) ** 4 * 11 / q**4 < 1
    rank = F(251, 250) * 128 * F(5 * 8**10, q) ** 128 / F(5) ** 48
    assert rank < F(1, 2**63)
    for n, r in ((1, 398), (2, 563), (12, 1378)):
        assert D * (n * 157352 + 1) < r * r
    assert D * (F(1, 16**128) + F(1, 2**390)) < F(1, 2**388)
    for split in (False, True):
        grid = e.mixture.half_grid() if split else e.mixture.grid()
        mass = sum(grid)
        assert mass == 16 ** (64 if split else 128)
        moments = [
            F(sum(w * (j - 4816) ** d for j, w in enumerate(grid)), mass)
            for d in range(5)
        ]
        assert moments[1] == 0 and moments[2] == 157352 * (1 + split)
        t = 1900 if split else 1300
        loss = t * (D - P) + D * 27 * (moments[4] + 1) / (256 * t**3) + F(1, 1000)
        print("split", split, "4th", moments[4], "mean deficit", float(loss))
        assert loss < (21 if split else 15)
    assert digitbounds()[1] == 1057


def weightbounds(i):
    p = e.cells[i]
    ref = p[4816]
    slope = max(-((p[j] - ref) // (4816 - j)) for j in range(4816))
    assert all(ref + slope * (j - 4816) <= y for j, y in enumerate(p))
    m = 4 if i == 1 else 5
    data = []
    for split in (False, True):
        grid = e.mixture.half_grid() if split else e.mixture.grid()
        den = e.mixture.DEN
        u = (
            [(e.mixture.quartic(i, j) + den - 1) // den for j in range(len(p))]
            if split
            else p
        )
        assert all(a >= b for a, b in zip(u, p, strict=True))
        a, b, c = e.mixture.COEFFICIENTS[i][2:]
        assert c > 0 and 8 * a * c > 3 * b * b
        error = sum(
            w * max(u[j] - ref, slope * (4816 - j)) ** 2 for j, w in enumerate(grid)
        )
        spread = upper_root(D * error / sum(grid)) + slope
        norm = upper_root(
            D * sum(w * u[j] ** 2 for j, w in enumerate(grid)) / sum(grid)
        )
        data.append((spread, norm))
    print(
        "band",
        i,
        "copies base slope",
        m,
        ref,
        slope,
        "whole and half L2 ceilings",
        data,
    )
    return m, ref, slope, data


def geometry(j, dense):
    v = 171 * (j - 2) % 512
    seq = range(v, 30720, 512)
    rows = [(h - 15808) // 128 for h in seq if 15808 <= h < 29760]
    early = [r for r in rows if r < 60]
    assert len(early) == 15 and all(v - u == 4 for u, v in zip(early, early[1:]))
    late = [r for r in rows if 68 <= r <= 108]
    assert len(late) >= 10 and len(set(r % 11 for r in late[:10])) == 10
    assert [sum(k < 12288 and k // 16 % 3 == d for k in seq) for d in range(3)] == [
        8,
        8,
        8,
    ]
    n = (
        sum(14368 <= k < 15808 for k in seq)
        + sum(dense or r < 60 or r >= 65 for r in rows)
        + 8
    )
    assert 36 <= n <= 39
    return n, 1378 + 6 * 563 + (n - 24) * 398


def score(terms, split_count, dense):
    counts = {}
    results = [0] * 4
    for j in range(512):
        n, sd = geometry(j, dense)
        counts[n] = counts.get(n, 0) + 1
        i = e.bands[j]
        m, b, l, ((s, t), (sh, th)) = terms[i]
        a = sum((3312 + 80 * 29 + k) % 512 == j for k in range(8 * split_count))
        assert a in (0, 1)
        weight = m * b * P - l * (16 * m + 6 * a)
        spread = (m - a) * s + a * sh
        norm = (m - a) * t + a * th
        margin = (n + 8) * 4816 - 201000
        assert margin > 0 and weight > 0
        results[i] += margin * weight - m * b * 15 * n - spread * sd - norm * 8 * 1057
    lower = sum(results) * derivative / (850 * 10**9)
    print("E0 live", dense, "splits", split_count, "cell counts", counts)
    print("band lower bounds", list(map(int, results)))
    print("E[1_E (T-1480)+] lower", float(lower), "floor", lower // 1)
    assert sum(results) > 448 * 10**12
    if dense and split_count == 0:
        assert sum(results) > 3293 * 10**12 and lower > F(13013, 100)
    assert lower > (125 if dense else 17)


P = F(99672, 100000)
a = F(1480 * 1580**3, 1600**4 * 480**3)
derivative = 4 * a * 655**3 * F(371, 100000)
assert 4 * a * 655**3 * (F(371, 100000) * 201000 - 90) - 3 * a * 655**4 >= 1480
assert e.cut / e.alpha < 850 * 10**9
if __name__ == "__main__":
    check_moments()
    terms = [weightbounds(i) for i in range(4)]
    for dense in (False, True):
        for split_count in (0, 1, 4):
            score(terms, split_count, dense)
