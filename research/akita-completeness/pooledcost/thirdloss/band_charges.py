from fractions import Fraction as F
from functools import cache
from math import ceil
from pathlib import Path

from column_curve import majorant
from hinge import earlier
from partial_price import RATE, case
from partial_rank import loss
from payments import omitted
from soft_planes import plane
from weighted_list import HIGH, LOW, MAXIMUM, SCALE, SHARED, TAPS, bias
from window_prices import SHARE

OPEN = (2250, 2600, 2750, 2850)
FLAT = F(8, 5)


def factor(k):
    return F(3, 2) if k == 2250 else F(9, 5)


@cache
def coefficients():
    out = Path(__file__).with_name("tapers.txt").read_text().splitlines()
    rows = [tuple(map(int, s.split())) for s in out]
    assert len(rows) == 4 * (len(TAPS) + len(OPEN)) and all(len(r) == 4 for r in rows)
    return rows


@cache
def aggregate(k):
    index = (*TAPS, *OPEN).index(k)
    args = (0, FLAT) if k in TAPS else (3, factor(k))
    tests = []
    for level in range(8):
        row = coefficients()[4 * index + min(3, level)]
        t, c = majorant(row, *args)
        norm, moments = plane(level)
        a = sum(x * y for x, y in zip(c, moments, strict=True))
        b = sum(abs(x) * norm**r for r, x in enumerate(c) if r)
        assert min(a, b, t) >= 0
        tests.append((t, a, b))
    t, x, n = (sum(col) / 8 for col in zip(*tests, strict=True))
    if k in TAPS:
        return t, earlier * (x + bias(k) * n) / SHARE
    _, _, a, b, d = loss(k)
    return t, earlier * (x + (a + b) * n) / SHARE, earlier * d * n / SHARE


def optimize(options, total):
    costs = {0: F()}
    for group in options:
        out = {}
        for i, m in costs.items():
            for j, x in group:
                if i + j <= total:
                    out[i + j] = max(out.get(i + j, 0), m + x)
        costs = out
    return max(costs.values())


def four():
    def terms(table, j):
        starts = [0] + [x + 1 for x, _ in table[:-1]]
        return [(v, aggregate(k)[j]) for v, (_, k) in zip(starts, table, strict=True)]

    return tuple(
        optimize([terms(LOW, j)] + 3 * [terms(HIGH, j)], MAXIMUM) for j in range(2)
    )


def opening(high, per, extra):
    total = SHARED + 764 - (3072 if high else 0)
    assert total < 4 * OPEN[-1]
    step = (per - omitted(3)) / 2
    assert step > 0
    entries = []
    for misses in range(total // OPEN[-1] + 1):
        left = total - OPEN[-1] * misses
        fees = [(0, tuple(F(x, RATE) for x in case(508)))]
        if misses == 3:
            assert left < OPEN[0]
            widths = [(509, OPEN[0])]
        else:
            widths = zip((509, *OPEN[1:-1]), OPEN[1:], strict=True)
        for start, k in widths:
            t, a, d = aggregate(k)
            fees.append((start, (t + (factor(k) - 1) * step, a, d)))
        t, a, d = (
            optimize([[(m, v[j]) for m, v in fees]] * (10 - misses), left)
            for j in range(3)
        )
        entry = (t + misses * per, a, d)
        print(
            "block 15 width total, omitted, threshold, grid and fixed-frequency costs in trillionths",
            total,
            misses,
            *(ceil(x * SCALE) for x in entry),
        )
        entries.append(entry)
    return (*map(max, zip(*entries, strict=True)), extra)


def main():
    print("taps or cap, threshold and remainders in trillionths")
    for k in (*TAPS, *OPEN):
        print(k, *(ceil(v * SCALE) for v in aggregate(k)))
    print("block 29 targets 0 to 3", *(ceil(x * SCALE) for x in four()))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
