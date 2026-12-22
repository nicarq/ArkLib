from fractions import Fraction as F
from collections import Counter
from bisect import bisect_right
from json import loads
from itertools import pairwise
from math import ceil
from os import environ
from pathlib import Path

from event_lists import quote, t

ROOT = Path(environ["TMPDIR"])
C, P, BAND = loads(Path(environ["TARIFF"]).read_text())
M = [5, 4, 5, 5]
MAXIMUM = [12928, 12577, 12928, 12928]
U = 10**12
R = F(2**32, 4294967197)
ERROR = F(9, 2 * 4294967197**2)
MAXIMA = (51000, 51000, 51000, 1108)


def regular(index, row):
    m = M[index]
    d = dict(row)
    assert len(d) == len(row)
    pos = 0
    start = 19264 + (4816 if index < 2 else 0) + (224 if index in [1, 2] else 0)
    maximum = (m - 1) * 14336 + 7300
    assert maximum // m == MAXIMUM[index]
    for x, level in enumerate(C):
        if not level:
            continue
        high = min(
            MAXIMUM[index], bisect_right(P[index], (5 * level - 1) // (3 * m) + 1) - 1
        )
        jump = 50 * x - 49 - start - m + 1
        low = max(0, -((76272 - jump) // m))
        for e in range(high, low - 1, -1):
            z = jump - m * e
            assert z > 0
            assert (5 * d[z] + 3 * U) * m * (P[index][e] - 1) >= 5 * U * level
            pos += 1
    print("reversed positive prices", index, pos, flush=True)


def special(index, row):
    guide = [C[0]]
    slope = 0
    for j in range(1, 3500):
        slope = max(slope, C[min(j, 2850)] - guide[-1])
        guide.append(guide[-1] + slope)
    values = []
    m = M[index]
    for j in range(-386, 1624):
        best = 0
        for e in range(0, MAXIMUM[index] + 1, 2):
            z = min(MAXIMUM[index], e + 1)
            c = 50 * j + 19264 + m * (z + 1) + 48 + 224 * index
            a, r = divmod(c, 50)
            w = m * (P[index][e] - 1)
            fee = 50 * guide[a] + r * (guide[a + 1] - guide[a])
            if (fee - 30 * w) * U > best * 50 * w:
                best = ((fee - 30 * w) * U + 50 * w - 1) // (50 * w)
        values.append(best)

    def value(x):
        p, q = divmod(x + 19300, 50)
        return (50 - q) * values[p] + (q * values[p + 1] if q else 0)

    scores = {n: value(n) for n in range(-19300, 81137, 2)}
    for k in range(3, -1, -1):
        scores = {
            n: sum(scores[n + 56 * d * d] for d in range(-8, 8))
            for n in range(-19300, 66801 + k * 3584, 2)
        }
    knots = {
        x: ceil(R**4 * F(scores[x], 50 * 65536) + ERROR * max(values))
        for x in range(-19300, 66801, 50)
    }
    assert len(row) == 86017
    for z, (x, v) in enumerate(row, -19264):
        assert x == z
        p, q = divmod(x, 50)
        assert 50 * v >= (50 - q) * knots[50 * p] + q * knots[50 * p + 50]
    print("independent four-step convolution", index, len(row), flush=True)


def initial(averages, cap):
    assert len(averages) == 481
    values = t.tops(averages, cap)
    assert values == sorted(values, reverse=True)
    assert all(0 <= x <= cap and y > 0 for x, y in values)
    counter = Counter()
    for price, mass in values:
        counter[mass] += 1
    assert counter == Counter([t.GRIDP[-1], *[a - b for a, b in pairwise(t.GRIDP)]])
    total = sum(v * p for v, p in values)
    targets = iter(reversed(values))
    cost = F()
    spare = F()
    for p, q, x in zip(t.GRIDP, t.GRIDP[1:], averages[1:]):
        assert cap >= x >= 0 and q < p
        omitted = 1 - p
        while spare < omitted:
            value, length = next(targets)
            cost += value * length
            spare += length
        if omitted == 0:
            budget = 0
        else:
            budget = cost - (spare - omitted) * value
        assert total - budget >= p * x
    return values


def prefixes():
    result = {}
    all_data = [
        row
        for name in ("active", "priced")
        for row in loads((ROOT / f"{name}.json").read_text())
    ]
    for count, flag, opening, data in all_data:
        lists = []
        for vals, cap in zip(zip(*data, strict=True), MAXIMA, strict=True):
            averages = [F(a, 10**4) for a in vals]
            lists.append(initial(averages, cap))
        histogram = {}
        for j, series in enumerate(lists):
            cumulative = F()
            for price, length in series:
                cumulative += length
                histogram.setdefault(cumulative, []).append((j, F(price)))
            assert cumulative == 1
        coeffs = [None] * 4
        prev = F(1)
        merged = []
        for x, assignments in sorted(histogram.items(), reverse=True):
            if x < prev:
                merged.append((prev - x, *coeffs))
            for i, z in assignments:
                coeffs[i] = z
            prev = x
        merged.append((prev, *coeffs))
        result[count, flag, opening] = merged[::-1]
    return result


def check_poly(row, group):
    origin, a, b, c, e = group
    assert min(a, b, c) >= 0 and e > 0

    def poly(t):
        return a * U + b * 10**9 * t + c * 10**6 * t * t + e * t**4

    pivot = 0
    while 4 * e * pivot**3 + 2 * c * 10**6 * pivot + 10**9 * b >= 0:
        pivot -= 1
    pivot += 1
    rate = 4 * e * pivot**3 + 2 * c * 10**6 * pivot + 10**9 * b
    assert rate >= 0
    bound = poly(pivot) - rate
    assert bound >= 0
    assert max((y for x, y in row if x - origin < pivot), default=0) * U <= bound
    assert all(poly(x - origin) >= y * U for x, y in row if x - origin >= pivot)


def integral():
    tables = loads((ROOT / "tables.json").read_text())
    for i in range(4):
        regular(i, tables[i])
    for i in range(2):
        special(i, tables[4 + i])
    outputs = prefixes()
    values = loads(Path(__file__).with_name("prices.json").read_text())
    values.extend(loads(Path(__file__).with_name("active_prices.json").read_text()))
    assert len(values) == len({(l, joint) for l, joint, _, _ in values}) == 20
    for l, joint, z, coefficients in values:
        denom = F(15037, 25000)
        base = F(z, U)
        groups = Counter()
        for j, i in enumerate(BAND):
            groups[i + 4 * (i < 2 and (not joint or 96 <= j < 112))] += 1
        parts = []
        for k, count in groups.items():
            entry = coefficients[str(k)]
            check_poly(tables[k], entry)
            anchor, a, b, c, e = entry
            i = k % 4
            w = count * M[i] * P[i][MAXIMUM[i]]
            for mass, m, v, u, h in outputs[l, joint, k < 2]:
                x = max(F(), (h - anchor) / 1000)
                mu = m / 1000
                s = v / 1000
                q = u / 1000
                power = (
                    q**4 + 4 * s * q**2 * x + 6 * s * s * x * x + 4 * mu * x**3 + x**4
                )
                price = (
                    a + b * (mu + x) + c * (s * s + 2 * mu * x + x * x) + e * power
                ) / U
                parts.append((max(F(), price - F(37, 25000)), w * mass))
        area = sum(max(F(), v - base) * length for v, length in parts)
        value = (denom * area + base * t.S) / (denom + base)
        budget = F(t.S)
        consumed = F()
        for price, length in sorted(parts, reverse=True):
            take = min(budget / (denom + price), length)
            budget -= take * (denom + price)
            consumed += take
            if not budget:
                break
        assert not budget and 0 <= t.S - consumed * denom <= value
        diff = (
            512 * F(201, 200) * (1 - F(quote.CDF[7300], quote.MASS))
            + F(204 + 427 * joint, U)
            + F(1, 2**32)
        ) * t.S
        rate = F(5 * 10**9 * 200, 199) / quote.G
        print(
            "case, joint, crossing and dual ppb",
            l,
            int(joint),
            ceil(rate * (t.S - consumed * denom + diff)),
            ceil(rate * (value + diff)),
            flush=True,
        )


if __name__ == "__main__":
    assert __debug__
    integral()
