from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import pairwise
from math import ceil, comb

from prices_mean import (
    CAP,
    CUBIC,
    DENSITY,
    KIND,
    LOW,
    ORDERS,
    OUTER,
    book,
    carried,
    columns,
    errors,
    full,
    half_quantile,
    losses,
    norms,
    profile,
    quote,
    signed_mean,
    t,
    upper_kernel,
)
from totals_mean import NAMES, read_prices

control = full.control


def moments():
    scalar = [
        sum(F(2 * x * x - 43, 2) ** r for x in range(-8, 8)) / 16 for r in range(5)
    ]
    assert scalar[:4] == [1, 0, F(1513, 4), 5151]
    upper = [1, *(scalar[r] + F(198, t.Q) * F(85, 2) ** r for r in range(1, 5))]
    grouped = [F(1)] + [F()] * 4
    for k in range(128):
        w = 1 if k % 4 == 0 else 2
        grouped = [
            sum(comb(r, j) * w**j * upper[j] * grouped[r - j] for j in range(r + 1))
            for r in range(5)
        ]
    limits = [1, F(1, 1000), book.NPT, CUBIC, 3 * book.NPT**2]
    for r in range(1, 5):
        assert grouped[r] + F(9 * (224 * 1200) ** r, t.Q**4) < limits[r]
    assert 2 * 448 * sum(z[1] for z in book.transform(False)) < 56000 * book.UNIT
    for r in range(1, 5):
        y = [
            (2 * (((2 * k + 8) // 16 + 8) % 16 - 8) ** 2 - 43) ** r for k in range(128)
        ]
        assert y == y[::-1] and sum(y) >= 0 and 3 * 16 < 64
        for u in (1, 3):
            upper = 0
            for k, a in enumerate(y):
                lo, hi = book.cos_bound(2 * u * (2 * k + 1))
                upper += a * (lo if a < 0 else hi)
            assert upper < 0
    print("independent opening upper moments", *(ceil(x * 1000) for x in grouped[1:]))
    print("first and third harmonics checked through degree four")


def means():
    winners = Counter()
    for mass in t.GRIDP:
        rates = {s: t.root(t.DENSITY / mass, s, 10**8) for s in ORDERS}
        assert all(x**s * mass >= t.DENSITY for s, x in rates.items())
        y = list(upper_kernel(KIND, 0, 1))
        for r in range(1, 5):
            for m in range(1, r + 1):
                val, order = min(
                    (upper_kernel(KIND, m, s)[r] * x, s)
                    for s, x in rates.items()
                    if m * s <= 64
                )
                y[r] += val
                winners[order] += 1
        exact = [
            t.up(
                sum(comb(r, j) * y[j] * LOW[r - j] for j in range(r + 1))
                + errors()[r] * rates[2]
            )
            for r in (2, 4)
        ]
        assert (*exact, t.up(y[4])) == signed_mean(mass)
    assert winners[1] > 0
    print("all mass and degree minima, first order", sum(winners.values()), winners[1])


def forward():
    for j, band, (counts, groups, dense) in columns():
        sources = [
            next(i for i in range(512) if (3 * i + k) % 512 == j) for k in (1, 2)
        ]
        first = 15 if 15 * 1024 + sources[0] >= 15808 else 16
        old = Counter()
        for b in range(30):
            if first <= b < first + 7 or 24 <= b < 29:
                continue
            for side in (0, 512):
                x = 1024 * b + sources[1] + side
                if x < 12288:
                    typ = x // 16 % 3
                elif x < 15808:
                    r = (x - 12288) // 32
                    typ = 3 if r < 60 else 4 if r < 65 else 5
                elif x < 29760:
                    typ = 6
                elif 30128 <= x < 30448 or 30464 <= x < 30528:
                    typ = 7
                else:
                    typ = 8 if x < 30536 else 9
                old[typ] += 1
        assert tuple(old[i] for i in range(10)) == counts
        assert first == 16 - dense
        assert sum(groups) + dense == 24
        assert band == quote.columns[j]
    assert {(3312 + i) % 512 for i in range(2320, 2352)} == set(range(32))
    print("all 512 high layouts and 32 split image placements")


def endpoints(levels):
    values = {}
    p = F()
    for v, w in levels:
        p += w
        values[p] = v
    assert p == 1
    return values


@cache
def empirical(i, halves):
    vals = control.distribution(64 if halves else 128)
    density = DENSITY if halves else quote.DENS
    rows = half_quantile() if halves else quote.quantile(i)
    seen = index = 0
    positions = [(z + halves, x) for z, x in zip(t.P[i], vals, strict=True) if x][::-1]
    p = F()
    n = sum(vals)
    for value, w in rows:
        while (seen + positions[index][1]) * density <= n * p:
            seen += positions[index][1]
            index += 1
        assert positions[index][0] == value
        p += w
    return endpoints(rows)


@cache
def inverse(credit):
    return control.guard(norms(4, credit))


@cache
def checked_lists(key):
    caps = (CAP, CAP, CAP, CAP, t.HI - carried.ORIGIN)
    return tuple(
        control.list_check(x, cap) for x, cap in zip(profile(*key), caps, strict=True)
    )


@cache
def reverse(i, key, split, weak):
    first, square, fourth, opening, heights = checked_lists(key)
    norm = opening if i < 2 else fourth
    bins = [norm, heights, inverse(False), inverse(True), empirical(i, False)]
    if split:
        bins.append(empirical(i, True))
    if weak:
        bins.extend((first, square, fourth))
    prev = [None] * len(bins)
    total = [F(), F()]
    cost = [[F()] * 5 for _ in range(2)]
    scale = t.PROB * quote.TRANS * t.BETA / quote.G
    jumps = t.tariff(i)
    for hi, lo in pairwise(sorted({0}.union(*bins), reverse=True)):
        prev = [m.get(hi, y) for m, y in zip(bins, prev, strict=True)]
        norm, z, direct, response, whole = prev[:5]
        price = whole * (t.M[i] - int(split)) + (prev[5] if split else 0)
        h = max(t.LO, carried.ORIGIN + z)
        (a, s), (b, r) = next((a, b) for a, b in pairwise(jumps) if a[0] <= h <= b[0])
        budget = ((b - h) * s + (h - a) * r) / (b - a)
        ratio = (norm / budget) ** 4
        unit = (hi - lo) * scale * price
        total[0] += unit * direct * t.up(ratio, 10**18)
        total[1] += unit * response * t.up(max(F(), ratio - 1), 10**18)
        if weak:
            u, v, w = prev[-3:]
            terms = (0, 4 * 224 * w**3, 6 * 224**2 * v**2, 4 * 224**3 * u, 224**4)
            for row, c in zip(cost, (direct, response), strict=True):
                for k in range(1, 5):
                    row[k] += OUTER * c * unit * terms[k] / budget**4
    return total, cost


def compare():
    rates, bases, _ = read_prices()
    total = [
        t.PROB * (losses() + F(1, 2**490)),
        t.PROB * losses() * 5 * quote.TRANS * t.S / quote.G,
    ]
    fees = {k: [F()] * 5 for k in rates}
    for j, band, key in columns():
        weak = 96 <= j <= 111
        base, add = reverse(band, key, j <= 31, weak)
        for b, name in enumerate(NAMES):
            total[b] += base[b]
            if weak:
                for r in range(1, 5):
                    fees[name, j % 8][r] += add[b][r]
    for k, row in fees.items():
        assert tuple(t.up(x, 10**6) for x in row) == rates[k]
    assert all(ceil(v) == bases[name] for name, v in zip(NAMES, total, strict=True))
    print("reverse integrations", reverse.cache_info().currsize, "and 64 digit rates")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use assertions.")
    moments()
    forward()
    means()
    compare()
