import hashlib
import json
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import ceil, isqrt

from baseline import ROOT, PRICE, bands, rates, guide
from local_cost import (
    S,
    M,
    DY,
    P,
    GRID,
    WORDS,
    EPS,
    RHO,
    env,
    from_capture,
    moment,
    penalty,
    pooled,
    profile_bounds,
    single,
    split,
    upper,
    tick,
)


def check_law():
    assert hashlib.sha256(
        (ROOT / "pooledcost/Statement.lean").read_bytes()
    ).hexdigest() == (
        "0da1e9c570275d54f19a5f0abcb4e2fd7933ac2f49b7409eee527780c66e59b0"
    )
    assert (ROOT / "refs/schedule-catalog.tsv").read_text().splitlines()[93].split(
        "\t"
    )[5] == "73231"
    levels, rr, bb = json.loads(PRICE.read_text())
    assert bb == bands and rr == rates and len(levels) == 2851
    assert (
        hashlib.sha256(json.dumps([levels, rr]).encode()).hexdigest()
        == env.c.PRICE_HASH
    )
    assert all(
        a <= b and 2 * b <= a + c for a, b, c in zip(guide, guide[1:], guide[2:])
    )
    for z in range(172033):
        assert 50 * levels[min(2850, (z + 49) // 50)] <= tick(guide, z)
    direct = Counter()
    for x, y, d, e in product(range(-8, 8), repeat=4):
        assert 126976 * d * d <= 3 * (x + 16 * y + 256 * d) ** 2 + 83776
        direct[56 * (x * x + y * y + d * d + e * e)] += 1
    assert sorted(direct.items()) == GRID
    exc = F(204, 10**12) + 13888 * F(343 + 451, 10**18) + F(251 * 218, 250 * 2**289)
    assert exc <= F(216, 10**12)
    V0 = 7726610880
    factor = F(1000, 199) / (S - F(3, 5) * 509958579976)
    assert ceil(10**9 * factor * (S - F(3, 5) * V0) * F(1003291, M)) == 12415777081
    assert 3 + F(12415777081 * 8078, 10**9) < 100309 < 3 + F(12415777081 * 8079, 10**9)
    assert ceil(10**9 * factor * (S - F(15037, 25000) * V0) * exc) <= 3
    for v in [V0, 480 * 10**9]:
        for b in [150, F(64385531719471, 62500000000), 1200]:
            prob = (1470 - b) / (M * (F(S, v) - F(3, 5)) - 10)
            print(
                "conditional threshold for A above 10 ppm, V, B, ppb",
                v,
                b,
                int(prob * 10**9),
            )


def check_coefficients():
    coeff = F(1480 * 1580**3 * 10**12, 1600**4 * 480**3)
    for u in range(860161):
        k = 14 * M + 2424 * u
        d = max(0, 1286 * u - 104 * M)
        n = coeff.numerator * (k + d) ** 3
        den = coeff.denominator * k**3
        low = 8000 if 8 * u < 750000 else 9800 if 8 * u < 800000 else 10600
        assert low * den <= n <= 26000 * den
    for r, bound in [
        (750000, F(241, 1000)),
        (800000, F(256, 1000)),
        (865000, F(2754, 10000)),
    ]:
        assert moment(r)[0] / 1000 <= bound
    assert moment(6180000)[0] < 1885 and moment(4425000)[0] < 1354
    assert moment(4425000)[1] < 756**2
    assert 26000 * F(2754, 10000) ** 4 < 150
    assert F(189, 155) * F(1774, 1000) * F(14, 100000) * 8 < F(2424, M)
    assert F(189, 155) * 11 < 14
    assert 31 * (F(1354, 1000) ** 4 + 3 * F(27, 25) ** 4) + 460 * (
        F(756, 1000) ** 2 + F(27, 25) ** 2
    ) == F(64385531719471, 62500000000)
    print("checked 860161 coefficient bands")


def basic_prices(e):
    return [
        (50 - (u + 49) % 50) * guide[e + (u + 49) // 50]
        + ((u + 49) % 50) * guide[e + (u + 49) // 50 + 1]
        for u, m in GRID
    ]


def direct_lines(prices, counts, top, intervals):
    mass = sum(counts)
    out = []
    for edge in intervals:
        p = F(sum(edge), 2 * P)
        i = 0
        left = mass
        while left - counts[i] >= mass * p:
            left -= counts[i]
            i += 1
        z = prices[i]
        error = EPS * max(0, top - z)
        excess = F(RHO * sum(c * max(t - z, 0) for c, t in zip(counts, prices)), mass)
        out.extend(ceil(excess) + error + j * (DY // P) * z for j in edge)
    return tuple(out)


def direct_block(ref, intervals):
    grids = list(map(basic_prices, ref))
    top = sum(g[-1] for g in grids)
    lo = sum(g[0] for g in grids)
    step = max(1, ceil(F(top - lo, 256)))
    combined = Counter({lo: 1})
    for values in grids:
        counts = Counter()
        for t, (_, mass) in zip(values, GRID):
            x = t - values[0]
            left = x // step * step
            counts[left] += mass * (left + step - x)
            counts[left + step] += mass * (x - left)
        next_sum = Counter()
        for x, m in counts.items():
            for y, n in combined.items():
                next_sum[x + y] += m * n
        combined = next_sum
    assert sum(combined.values()) == (WORDS * step) ** 8
    keys = sorted(combined)
    assert direct_lines(keys, [combined[k] for k in keys], top, intervals) == pooled(
        ref, intervals, 256
    )


def check_column(row, intervals):
    m, ea, bids = upper(row, "inverse", intervals)
    _, _, fees = penalty(row, "inverse")
    coeff, s = profile_bounds(row.u, row.r)
    assert m == coeff * s**4
    counts = [n for u, n in GRID]
    ceiling = (row.base() + 28672 + 49) // 50
    if row.band < 2:
        start = basic_prices(ea)
    for e in range(ea, ceiling + 1):
        h = max(0, 50 * e - 49 - row.base())
        rad = F(row.rad, 4096)
        lowroot = F(isqrt(65536 * h * 4096**2), 4096)
        z = (
            max(126976 * h - 448 * 83776, 3 * max(0, lowroot - rad) ** 2)
            - 3 * F(6801, 125) * row.u
        ) / 126976000
        exact = F(50 * row.weight, M) * coeff * max(0, z) ** 4
        if e - ea < len(fees):
            assert fees[e - ea] <= exact
        else:
            assert exact >= (
                basic_prices(ceiling)[-1] if row.band < 2 else 50 * guide[ceiling]
            )
        if row.band < 2:
            delta = [x - y for x, y in zip(basic_prices(e), start)]
            assert delta == sorted(delta)
            lines = direct_lines(delta, counts, delta[-1], intervals)
            assert lines == tuple(
                x - y for x, y in zip(single(e, intervals), single(ea, intervals))
            )
            max_value = delta[-1]
        else:
            max_value = 50 * guide[e]
            lines = tuple(max_value * j * (DY // P) for pair in intervals for j in pair)
        for i, pair in enumerate(intervals):
            idx = 2 * i
            top = pair[-1] * (DY // P) * max_value
            assert top <= DY * exact or all(
                lines[t] <= bids[t] + DY * exact for t in (idx, idx + 1)
            )


def independent():
    rows = from_capture(56, 3)
    intervals = split(1)
    assert intervals[0][0] == 0 and intervals[-1][-1] == P
    assert all(a < b and b == z for (a, b), (z, d) in zip(intervals, intervals[1:]))
    for j in [0, 80, 232]:
        ref = tuple((r.base() + 49) // 50 for r in rows[j : j + 8])
        direct_block(ref, intervals)
    chosen = tuple(
        intervals[i]
        for i in [0, 13, 20, 25, 28, 29, 30, 31, 35, 47, len(intervals) - 1]
    )
    for j in [0, 79, 80, 239, 240, 271, 272, 511]:
        check_column(rows[j], chosen)
    print(
        "independent convolution, sum and all bin checks, three blocks and eight columns"
    )


if __name__ == "__main__":
    assert __debug__
    check_law()
    check_coefficients()
    independent()
