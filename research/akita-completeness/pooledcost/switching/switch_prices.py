from fractions import Fraction as F
from functools import cache
from hashlib import sha256
from itertools import accumulate
from math import ceil, floor
from pathlib import Path

from opening import BANDS, EPS, GRID, RHO, J, L, M, c, g, powers
from score_prices import (
    BASE,
    COEFFICIENTS,
    COUNTS,
    DEN,
    HIGH,
    MAX,
    RESPONSE,
    SHIFT,
    SMALL,
    increments,
    low,
)

SURCHARGES = (2400, 2050, 2000, 2000)
SCALES = (
    (5982, 160, 415, 250000000, 750),
    (6000, 135, 375, 24000000, 750),
    (5677, 120, 340, 2400000, 750),
    (5633, 85, 275, 960000, 750),
    (5712, 50, 190, 800000, 750),
    (5577, 30, 60, 480000, 750),
    (5238, 120, 330, 1200000, 950),
    (5794, 30, 60, 1200000, 950),
)
UNITS = 10**6
KNOTS = 2364


@cache
def finite():
    data = Path("population.txt").read_bytes()
    assert (
        sha256(data).hexdigest()
        == "7800bfb2551aa19c61d8fd2208117e8be8303b076c6d7dd87fab860b13319281"
    )
    tab = list(map(int, data.split()))
    assert len(tab) == len(c) == 2851 and tab[-1] == 512 * J and min(tab) == 0
    assert all(a <= b for a, b in zip(tab, c, strict=True))
    return tab


@cache
def guide(empty):
    if empty:
        return g
    values = finite()
    path = values[:2]
    for k in range(2, len(c)):
        step = values[k]
        if 2250 < k <= 2451:
            step = max(
                step, path[2250] + (k - 2250) * ceil(F(c[2451] - path[2250], 201))
            )
        path.append(max(step, 2 * path[-1] - path[-2]))
    return path


@cache
def ticks(empty):
    a = guide(empty)
    assert 0 <= a[0] <= a[1] and all(x + z >= 2 * y for x, y, z in zip(a, a[1:], a[2:]))
    assert all(x >= y for x, y in zip(a, c if empty else finite(), strict=True))
    rows = []
    for k in range(KNOTS):
        vals = []
        for u, h in GRID:
            i, w = divmod(u + 49, 50)
            v = (50 - w) * a[k + i] + w * a[k + i + 1]
            vals.append(((L * v + 50 * J - 1) // (50 * J), h))
        assert vals[-1][0] <= 450 * L
        rows.append(vals)
    return rows


def rate(r):
    return ceil(F(100 * L, r))


@cache
def charges(empty, r):
    if not r:
        return c if empty else finite()
    n = rate(r)
    assert EPS * (8 * 450 * L + n) <= 8 * SMALL
    up = powers(n)
    rhs = (65536 * M * M) ** 8 * RHO.denominator
    values = []
    for row in ticks(empty):
        last = row[-1][0]
        u = sum(h * up(z - last) for z, h in row)

        def check(a, total=u, peak=last):
            return RHO.numerator * (total * up(peak - a)) ** 8 <= rhs

        lower, upper = -1, last + 4 * n
        while upper - lower > 1:
            i = (lower + upper) // 2
            if check(i):
                upper = i
            else:
                lower = i
        assert check(upper)
        values.append(ceil(F((upper + 2) * J, L)))
    up.cache_clear()
    assert values[0] <= J
    return values


@cache
def merged(factor):
    a = increments(low)
    b = increments(lambda x: factor * x**4 * (DEN // HIGH**4))
    return list(accumulate(sorted(a + b)[:RESPONSE], initial=0))


@cache
def images(i, empty):
    m = COUNTS[i]
    a, b, c2, d, e = COEFFICIENTS[i]
    scale = BASE * m
    assert 0 < e and 3 * d * d <= 8 * c2 * e
    assert 2 * b - 10 * c2 + F(75, 2) * d - 125 * e >= 0

    def numerator(s):
        t = max(-5 * scale // 2, s + empty * SURCHARGES[i] - 4816 * m - 194)
        return a * scale**4 + t * (
            b * scale**3 + t * (c2 * scale**2 + t * (d * scale + t * e))
        )

    table = [numerator(s) for s in range((m - empty) * MAX + 1)]
    assert min(table) >= 0 and table[0] <= table[1]
    assert all(u + w >= 2 * v for u, v, w in zip(table, table[1:], table[2:]))
    return table


def band(i, empty, scale):
    price, u, v, factor, shift = scale
    values = charges(empty, (u, v, 0, 0)[i])
    d = (BASE * COUNTS[i]) ** 4
    curve = images(i, empty)
    m = len(curve) - 1
    fees = merged(factor)
    binary = 224 if i in (1, 2) else 0
    tight = None
    count = 0
    for k in range((RESPONSE + binary + m + 49) // 50 + 1):
        n = 50 * k - 49 - binary
        lower, upper = max(0, n - RESPONSE), min(m, n + 49)
        if lower > upper:
            continue

        def test(s, target=n):
            return DEN * curve[s] + d * fees[max(0, target - s - SHIFT - shift)]

        a, b = lower, upper
        while a < b:
            h = (a + b) // 2
            if test(h) <= test(h + 1):
                b = h
            else:
                a = h + 1
        z = test(a)
        assert (a == lower or z <= test(a - 1)) and (a == upper or z <= test(a + 1))
        y = values[k] if k < len(values) else 513 * J
        err = J * z - price * y * DEN * d
        if tight is None or err < tight[0]:
            tight = err, k, a
        count += 1
    err, k, a = tight
    return floor(F(UNITS * err, J * DEN * d)), k, a, count


def slope(scale):
    t, x, y, _, _ = scale
    return t * (
        F(1, 4096)
        + F(sum(n * (rate(r) + 1) for n, r in zip(BANDS, (x, y))), 512 * 8 * L)
    )


def main():
    assert (BANDS, COUNTS) == ((80, 160, 32, 240), (5, 4, 5, 5))
    assert J == 10**9 and L == 16384 and DEN % HIGH**4 == 0
    assert KNOTS * 50 + MAX > 132500 >= (KNOTS - 1) * 50 + MAX
    print("ticks on final grid point", *(ticks(e)[-1][-1][0] for e in (0, 1)))
    print("case, band, live margin, knot, energy, count and same for structural zero")
    count = 0
    for j, scale in enumerate(SCALES):
        total = 0
        for i, n in enumerate(BANDS):
            a, b = (band(i, e, scale) for e in (0, 1))
            print(j, i, *a, *b)
            count += a[-1] + b[-1]
            total += n * min(a[0], b[0])
        level = scale[0] * UNITS + total // 512
        log = ceil(slope(scale) * UNITS)
        print(
            "lower level and upper log coefficient in millionths",
            j,
            level,
            log,
            flush=True,
        )
    print("price knots checked", count)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
