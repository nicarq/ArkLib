import itertools
import json
import sys
from bisect import bisect_right
from fractions import Fraction as F
from functools import cache
from math import ceil
from pathlib import Path

from singlelow import T, radical, slots
from tailsingle import N, W, dot, error, evaluate, orthogonal, reference

SCALE = 512 * 10**9
LEVELS, OLD, COLUMNS = json.loads(Path(sys.argv[1]).read_text())
BANDS = (24710, 24940, 20120, 19890)
WIDTH = (5, 4, 5, 5)
COUNTS = (80, 160, 32, 240)
A = F(3, 5)
B = F(37, 25000)
GAMMA = F(200, 199)
G = SCALE - A * 509958579976
D_FACTOR = 5 * GAMMA / G
PPB = 10**9
FAMILIES = {
    0: ((4, 1346), (4, 1507), (4, 1271), (4, 1274)),
    200: ((3, 1246), (4, 1407), (4, 1171), (4, 1174)),
    600: ((3, 1046), (4, 1207), (4, 996), (4, 999)),
    800: ((3, 946), (3, 1107), (3, 896), (3, 899)),
    1000: ((3, 846), (3, 1007), (3, 821), (3, 824)),
}


@cache
def christoffel(d, t):
    p = [F() for _ in range(d + 1)]
    for k in range(d + 1):
        x = orthogonal(k)
        coeff = evaluate(x, t) / dot(x, x)
        for i, y in enumerate(x):
            p[i] += coeff * y
    return tuple(round(x / p[-1]) for x in p)


@cache
def positive_hull(p):
    points = [(0, 0)]
    values = [evaluate(p, i) ** 2 for i in range(9521)]
    for x in range(1, 9521):
        z = values[x]
        while len(points) >= 2:
            (a, u), (b, v) = points[-2:]
            if (v - u) * (x - b) < (z - v) * (b - a):
                break
            points.pop()
        points.append((x, z))
    floor = [0]
    for (a, u), (b, v) in itertools.pairwise(points):
        floor.extend(
            u + (v - u) * r // (2 * (b - a)) for r in range(1, 2 * (b - a) + 1)
        )
    assert len(floor) == 19041
    assert all(x <= y for x, y in itertools.pairwise(floor))
    assert all(x <= y for x, y in zip(floor[::2], values, strict=True))
    return floor


@cache
def wall(i):
    n = WIDTH[i]
    levels = LEVELS
    size = 21041
    bounds = [(0, 1)] * size
    count = 0
    for x, p in enumerate(OLD[i]):
        value = n * (p - 1)
        center = BANDS[i] + n * (x + 1) - 1
        lo = bisect_right(levels, 3 * value // 5)
        hi = min(len(levels), (size + 48 + center) // 50 + 1)
        for j in range(lo, hi):
            k = 50 * j - 49 - center
            assert k >= 0
            if k >= size:
                continue
            a = 5 * levels[j] - 3 * value
            b = 5 * value
            u, v = bounds[k]
            if a * v > u * b:
                bounds[k] = (a, b)
            count += 1
    for j in range(1, size):
        a, b = bounds[j - 1]
        u, v = bounds[j]
        if a * v > u * b:
            bounds[j] = (a, b)
    print(
        "old band, positive steps, first positive excess",
        i,
        count,
        next(j for j, (a, b) in enumerate(bounds) if a),
        flush=True,
    )
    return bounds


@cache
def coverage(i, shift, d, t):
    p = christoffel(d, t)
    hull = positive_hull(p)
    w = wall(i)
    assert not w[shift][0]
    num, den = 0, 1
    marker = 0
    for k, y in enumerate(hull):
        a, b = w[k + shift]
        if not a:
            continue
        assert y > 0, (i, shift, d, t, k)
        if a * den > num * y * b:
            num, den, marker = a, y * b, k
    factor = F(num, den)
    mu = dot(p, p)
    kappa = F(ceil(factor * mu * 10**12), 10**12) / mu
    assert kappa >= factor
    for k, y in enumerate(hull):
        a, b = w[k + shift]
        assert kappa.numerator * y * b >= kappa.denominator * a
    sq = [
        sum(x * y for r, x in enumerate(p) for s, y in enumerate(p) if r + s == k)
        for k in range(2 * d + 1)
    ]
    assert mu == sum(v * reference()[k] for k, v in enumerate(sq))
    return p, kappa, mu, tuple(sq), marker


QUADRATIC = {
    0: (1846, 2007, 1671, 1673),
    600: (1446, 1607, 1271, 1273),
    800: (1246, 1507, 1171, 1173),
    1000: (1146, 1407, 1071, 1073),
}


def rate(i, shift, h, quadratic=False):
    d, t = (2, QUADRATIC[shift][i]) if quadratic else FAMILIES[shift][i]
    _p, scale, mu, sq, _marker = coverage(i, shift, d, t)
    e = max(
        sum(abs(a) * error(k, source) for k, a in enumerate(sq)) for source in (h, -1)
    )
    root = radical(T)
    return scale * mu, scale * root * e


def compare(shift, h, share, quadratic=False):
    charge = T * F(218, 2**289)
    total = 0
    lines = []
    for i in range(4):
        m, e = rate(i, shift, h, quadratic)
        gap = B * share - m
        if gap <= 0:
            return None
        maxw = OLD[i][-1] * WIDTH[i]
        total += COUNTS[i] * maxw * e * e / (4 * gap)
        lines.append((ceil(m * PPB), ceil(e * PPB)))
    charge *= D_FACTOR * SCALE
    charge += D_FACTOR * total
    return ceil(charge * PPB), lines


def layouts():
    sizes = []
    for p in range(1024):
        r = {
            ((1024 * b + p) - 15808) // 128
            for b in range(15, 29)
            if 15808 <= 1024 * b + p
        }
        late = {
            i
            for i in range(1024)
            if any((16768 + 11 * i + t) // 256 in r for t in (0, 10))
        }
        t0 = {
            (j + 256 * a - 16768) // 11
            for j in slots(p)
            for a in range(65, 110)
            if 0 <= 256 * a + j - 16768 < 11264
        }
        assert len(t0) == 176 and len(slots(p)) == 4 and len(r) >= 13
        assert set(slots(p)) == {slots(p)[0] + 64 * k for k in range(4)}
        assert all(0 <= i <= 108 for i in r)
        sizes.append(len(late | t0))
    assert min(sizes) == 273
    print("minimum root rows tested per channel", min(sizes))
    print(
        "root count suffices", [(h, 1024 - 273 + 4 * (h - 1) + 1) for h in range(1, 13)]
    )
    assert [
        sum((1 + int(i % 4 != 0)) ** r for i in range(128)) for r in range(N + 1)
    ] == W
    assert [COLUMNS.count(i) for i in range(4)] == list(COUNTS)


def output():
    for shift, family in FAMILIES.items():
        for i, (d, t) in enumerate(family):
            p, k, m, _sq, marker = coverage(i, shift, d, t)
            print(
                "band, guard increment, index of maximum, polynomial, mean ppt",
                i,
                shift,
                marker,
                p,
                ceil(k * m * 10**12),
                flush=True,
            )
        if shift in QUADRATIC:
            for h in (4, 5, 6):
                for a in (2, 4, 6, 8):
                    r = compare(shift, h, F(a, 10), True)
                    if r is not None and r[0] < 100309:
                        print(
                            "quadratic shift h share ppb",
                            shift,
                            h,
                            F(a, 10),
                            *r,
                            flush=True,
                        )
        for h in (-1, 6, 7, 8, 9, 10):
            for share in map(
                F, ("0.02", "0.05", "0.1", "0.2", "0.4", "0.6", "0.8", "1")
            ):
                r = compare(shift, h, share)
                if r is not None and r[0] < 100309:
                    print(
                        "shift, h, share, selected ppb, mean and error ppb",
                        shift,
                        h,
                        share,
                        *r,
                        flush=True,
                    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    layouts()
    output()
