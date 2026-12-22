from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import ceil

from coefficients import CAP, guides
from groups import REF, TARIFF
from offers import CELLS, LIMIT, PRICE, RATE, hull
from weights import band

CENTER = F(1, 4)
UNASSIGNED = (6, 7, 8, 9, 14, 15, 29)
PART = (0, 1, 2, 3, 4, 5, 10, 11)
FULL = (12, 13, *range(16, 23), *range(23, 29))
EXTRA = 4 * len(PART)
ACC = 10**12
GAIN = 10**7
RATE_DEN = 10000

OPTIONS = (
    (4, -2000, 7155, 1157),
    (4, 0, 7871, 1214),
    (4, 1500, 8626, 1259),
    (4, 3000, 9305, 1386),
    (4, 4500, 9128, 1657),
    (4, 6000, 8906, 2304),
    (4, 7000, 8924, 3331),
    (6, -2000, 9364, 818),
    (6, 0, 9226, 952),
    (6, 1500, 9042, 1101),
    (6, 3000, 8987, 1342),
    (6, 4500, 8897, 1742),
    (6, 6000, 8914, 2557),
    (6, 7000, 8885, 3865),
    (8, 0, 9009, 956),
    (8, 1500, 8917, 1129),
    (8, 3000, 8904, 1391),
    (8, 4500, 8899, 1830),
    (8, 6000, 8896, 2738),
    (8, 7000, 8880, 4230),
    (10, 0, 8920, 970),
    (10, 1500, 8907, 1155),
    (10, 3000, 8901, 1431),
    (10, 4500, 8892, 1899),
    (10, 6000, 8889, 2873),
    (10, 7000, 8876, 4499),
)


def placement():
    assert sorted(UNASSIGNED + PART + FULL) == list(range(30))
    result = []
    for r in range(64):
        i = band(8 * r)
        assert all(band(8 * r + j) == i for j in range(8))
        images = tuple(k for k in range(300) if (3312 + 8 * k) % 512 == 8 * r)
        assert (
            len(images) == CELLS[i] and len([u for u in images if 162 <= u <= 225]) == 1
        )
        fixed = sum(u // 10 in UNASSIGNED for u in images)
        choice = sum(u // 10 in PART for u in images)
        assert fixed + choice < CELLS[i]
        result.append((i, fixed, choice))
    assert sum(v for _, v, _ in result) == 70 and sum(w for _, _, w in result) == 80
    assert EXTRA == 32
    return result


def upper(rows, cost):
    best = {0: 0}
    for i, l, h in rows:
        current = {}
        for u, v in best.items():
            for j in range(h + 1):
                if u + j <= EXTRA:
                    x = v + cost[i, l + j]
                    if u + j not in current or current[u + j] < x:
                        current[u + j] = x
        best = current
    return best[EXTRA]


@cache
def polygon(i):
    return hull(i, TARIFF[i])


def prices(i, l):
    m = CELLS[i]
    n = m - l
    assert n >= 1
    a, b, slopes = polygon(i)

    def value(t, j):
        x, r = divmod(t * m, j)
        return j * a[x] + (r * slopes[x] if r else 0), b[x]

    edge = n * CAP
    cap = m * CAP
    end = (n - 1) * LIMIT + CAP
    u = []
    v = []
    for s in range(end + 1):
        if s <= edge:
            k, d = value(s, n)
        else:
            k, d = value(s - CAP, n - 1)
            k, d = k * b[cap] + d * a[cap], d * b[cap]
        u.append(k - n * REF[i] * (PRICE // 10**6) * d)
        v.append(d * m)
    dy = [y * b0 - x * b1 for x, y, b0, b1 in zip(u, u[1:], v, v[1:])]
    assert min(dy) >= 0 and min(v) > 0
    assert all(q * v[j + 2] <= dy[j + 1] * v[j] for j, q in enumerate(dy[:-1]))
    return u, v, dy


def tangent(info, steps, l, p, s, a, t):
    u, v, dy = info
    stop = len(dy)
    den = RATE_DEN * GAIN**p
    slope = a * GAIN**p
    term = t**p * RATE_DEN * PRICE
    bound = None
    x = 0
    for level, y in steps:
        k = level + 600 - 4816 * l - s
        while (
            x < stop
            and k > x
            and slope * dy[x]
            < term * v[x] * v[x + 1] * ((k - x) ** p - (k - x - 1) ** p)
        ):
            x += 1
        h = max(k - x, 0) ** p
        if x:
            assert slope * dy[x - 1] <= term * v[x - 1] * v[x] * (
                max(k - x + 1, 0) ** p - h
            )
        if x < stop:
            assert slope * dy[x] >= term * v[x] * v[x + 1] * (
                h - max(k - x - 1, 0) ** p
            )
        fee = y * den - slope * u[x] // v[x] - term * h
        if bound is None or fee > bound:
            bound = fee
    return ceil(F(bound * ACC, PRICE * den))


def constants(rows, inputs, options):
    bills = {key: {} for key in options}
    fields = sorted({(i, l + j) for i, l, h in rows for j in range(h + 1)})
    print("layout counts", sorted(Counter(rows).items()))
    for i, l in fields:
        curve = prices(i, l)
        for key in options:
            bills[key][i, l] = tangent(curve, inputs[i][0], l, *key)
        print("class, uncovered, last integer", i, l, len(curve[0]) - 1, flush=True)
    return {k: F(upper(rows, b), 64 * ACC) for k, b in bills.items()}


def radius(k, b, c=CENTER):
    p, _, a, t = k
    gap = RATE - F(a, RATE_DEN) * c - b
    if gap <= 0:
        return 0
    lo, hi = 0, 10**5
    while hi - lo > 1:
        x = (hi + lo) // 2
        if F(x * t, GAIN) ** p <= gap:
            lo = x
        else:
            hi = x
    assert F(lo * t, GAIN) ** p <= gap < F((lo + 1) * t, GAIN) ** p
    return lo


def main():
    inputs, _ = guides()
    rows = placement()
    bills = constants(rows, inputs, OPTIONS)
    print(
        "power, shift, slope numerator, scale numerator, constant in trillionths, radius"
    )
    for key, b in bills.items():
        r = radius(key, b)
        assert r > 0
        print(*key, ceil(ACC * b), r)
    for center in (180, 200, 220, 240, 250, 260, 280, 300, 350, 400, 500):
        print(
            "center in thousandths and radii",
            center,
            *(radius(k, b, F(center, 1000)) for k, b in bills.items()),
        )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
