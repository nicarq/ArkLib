"""Price the 512 columns before reading any L2 opening, bounding every opening cell at maximum."""

import argparse
import csv
from bisect import bisect_left
from fractions import Fraction as Q
from functools import cache
from hashlib import sha256
from pathlib import Path

from tiles import COUNTS, DIGIT_MEAN, TABLE, UNIT, quantile, square_cdf

RES = 128
BITS = 36
TILT = 14
LIMIT = 5820


def halves(i):
    x = 1 << (RES * BITS + i)
    a, b = 1 << BITS, (2 << BITS) + 1
    while a + 1 < b:
        m = (a + b) // 2
        if m**RES <= x:
            a = m
        else:
            b = m
    assert a**RES <= x < b**RES
    return a


low = [halves(i) for i in range(RES + 1)]


def exp_price(v, tilt=TILT):
    k = (v * tilt * RES + UNIT - 1) // UNIT
    u, l = divmod(k, RES)
    return (low[l] + 1) << u


weighted = list(map(exp_price, TABLE))


@cache
def price(n, H):
    return price_using(n, H, weighted)


def price_using(n, H, weights):
    e = H - n * DIGIT_MEAN
    assert e >= 0
    cdf = square_cdf(n)
    cutoff = quantile(n)
    t = 0
    for j in range((e + 49) // 50, (e + cutoff + 49) // 50 + 1):
        lo, hi = max(0, j * 50 - 49 - e), min(cutoff, j * 50 - e)
        w = cdf[hi] - (cdf[lo - 1] if lo else 0)
        t += w * weights[min(j, len(weights) - 1)]
    b = t.bit_length() - BITS - 1
    i = bisect_left(low, (t + (1 << b) - 1) >> b)
    assert t <= low[i] << b
    return (b - 512 * n) * RES + i


def prefix(blob):
    x = memoryview(blob).cast("b")[: 3072 * 128]
    assert len(x) == 3072 * 128 and max(map(abs, x)) <= 16
    es = [sum(v * v for v in x[j : j + 128]) for j in range(0, len(x), 128)]
    return [sum(es[j::512]) for j in range(512)]


def bill(z, d=0):
    assert len(z) == 512 and min(z) >= 0
    return sum(
        price(
            n,
            50
            * (
                (
                    z[j]
                    + DIGIT_MEAN * n
                    + 14336 * int(j < 240)
                    + 224 * int(80 <= j < 272)
                    + 128 * d
                    + 49
                )
                // 50
            ),
        )
        for j, n in enumerate(COUNTS)
    )


def check(rows):
    z = [list(map(int, r[2:])) for r in rows]
    assert len(z) == 48 and len({r[0] for r in rows}) == 48
    for d in range(4):
        b = [bill(e, d) for e in z]
        print(
            "omissions",
            d,
            "max bill scaled by",
            RES,
            max(b),
            "pass",
            sum(x <= LIMIT * RES for x in b),
        )


def batch(path):
    files = sorted(path.glob("iid*/L3_n0_input.i8"))
    assert len(files) == 48
    for f in files:
        blob = f.read_bytes()
        assert len(blob) == 5904 * 128
        yield [f.parent.name, sha256(blob).hexdigest(), *prefix(blob)]


def run():
    assert __debug__
    density = Q(2**32, 2**32 - 99) ** (40 * 128)
    assert density < Q(1001, 1000)
    power = 64 * TILT * Q(39, 40) - Q(LIMIT, 8)
    assert power >= 146
    assert density * (Q(512, 2**160) + Q(1, 2**146)) < Q(1, 2**145)
    assert bill([19750] * 512) <= LIMIT * RES < bill([20000] * 512)
    print("worst opening, 64-column exponent", power)
    for z in range(18000, 23001, 250):
        print(z, bill([z] * 512))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--runs", type=Path)
    p.add_argument("--output", type=Path)
    p.add_argument("--read", nargs="*", type=Path, default=[])
    args = p.parse_args()
    run()
    for path in args.read:
        with path.open() as source:
            rows = list(csv.reader(source))
        with path.with_name(path.name.replace("_z.csv", ".csv")).open() as source:
            for left, right in zip(rows, csv.reader(source), strict=True):
                assert left[:2] == right[:2]
                for j, n in enumerate(COUNTS):
                    opening = (
                        int(right[j + 2])
                        - int(left[j + 2])
                        - 4816 * n
                        - 224 * int(80 <= j < 272)
                    )
                    assert 0 <= opening <= 14336 * int(j < 240)
        check(rows)
    if args.runs:
        rows = list(batch(args.runs))
        check(rows)
        if args.output:
            with args.output.open("x", newline="") as handle:
                csv.writer(handle, lineterminator="\n").writerows(rows)
