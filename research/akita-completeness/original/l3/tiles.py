"""Exact comparison on eight adjacent columns with one conditional image law per group."""

import argparse
import csv
import sys
from bisect import bisect_left
from fractions import Fraction as Q
from functools import cache
from hashlib import sha256
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "reference"))
from prices import square_cdf

if not __debug__:
    raise RuntimeError("enable assertions")

UNIT = 10**9
TILT = 40
DIGIT_MEAN = 4816
COUNTS = [len(range(j + 3072, 5712, 512)) - int(j < 240) for j in range(512)]
src = (HERE / "fourier.txt").read_bytes()
assert (
    sha256(src).hexdigest()
    == "1c2162674cec7ac98cac950381641d6c09b836bb243d2420bed8afc7f3d58360"
)
TABLE = [int(line.split()[1]) for line in src.splitlines()]
assert all(int(line.split()[0]) == j * 50 for j, line in enumerate(src.splitlines()))
assert sorted(TABLE) == TABLE and TABLE[-1] == 512 * UNIT


@cache
def quantile(n):
    c = square_cdf(n)
    assert c[-1] == 1 << (512 * n)
    cutoff = bisect_left(c, c[-1] - (c[-1] >> 160))
    assert (c[-1] - c[cutoff]) << 160 <= c[-1]
    return cutoff


@cache
def logcost(n, h):
    vals = square_cdf(n)
    cutoff = quantile(n)
    e = h - DIGIT_MEAN * n
    assert e >= 0
    total = 0
    for j in range((e + 49) // 50, (e + cutoff + 49) // 50 + 1):
        lo, hi = max(0, j * 50 - 49 - e), min(cutoff, j * 50 - e)
        count = vals[hi] - (vals[lo - 1] if lo else 0)
        charge = TABLE[min(j, len(TABLE) - 1)]
        total += count << ((TILT * charge + UNIT - 1) // UNIT)
    bits = (total - 1).bit_length() - 512 * n
    assert total <= 1 << (512 * n + bits)
    return bits


def price(n, h):
    return logcost(n, max(DIGIT_MEAN * n, 250 * ((h + 249) // 250)))


def prefix(blob):
    x = memoryview(blob).cast("b")[: 3312 * 128]
    assert len(x) == 3312 * 128 and max(map(abs, x)) <= 16
    es = [sum(v * v for v in x[j : j + 128]) for j in range(0, len(x), 128)]
    return [
        sum(es[j::512]) + 224 * int(80 <= j < 272) + COUNTS[j] * DIGIT_MEAN
        for j in range(512)
    ]


def bill(h, d):
    assert len(h) == 512 and min(h) >= 0
    return sum(price(n, e + 128 * d) for n, e in zip(COUNTS, h, strict=True))


def run():
    positions = [
        {i for i in range(300) if (3312 + 8 * i) % 512 == 8 * j} for j in range(64)
    ]
    assert all(
        len(group) == COUNTS[8 * j] and len(group) == len({i % 10 for i in group})
        for j, group in enumerate(positions)
    )
    assert COUNTS == [5] * 80 + [4] * 160 + [5] * 272
    assert sum(map(len, positions)) == 300
    assert set(range(5712 % 512, 5904 % 512)) == set(range(80, 272))
    density = Q(2**32, 2**32 - 99) ** 640
    assert density < Q(1001, 1000)
    assert TILT * Q(39, 40) == 39
    assert density * (Q(512, 2**160) + Q(1, 2 ** (8 * 39 - 10624 // 64))) < Q(1, 2**145)
    assert Q(39, 40) ** 4096 < Q(1, 2**149)
    assert [quantile(n) for n in range(6)] == [0, 10941, 18352, 25095, 31515, 37734]
    print("image cutoffs", [quantile(n) for n in range(6)])
    for h in (45000, 47000, 48000, 49000, 50000, 51000, 52000, 54000, 56000):
        print("grid sum and log prices", h, *[price(n, h) for n in range(6)])


def batch(path):
    files = sorted(path.glob("iid*/L3_n0_input.i8"))
    assert len(files) == 48
    for f in files:
        blob = f.read_bytes()
        assert len(blob) == 5904 * 128
        yield [f.parent.name, sha256(blob).hexdigest(), *prefix(blob)]


def check(rows):
    h = [list(map(int, r[2:])) for r in rows]
    assert len(h) == 48 and len({r[0] for r in rows}) == 48
    print("recordings", len(h), "max H", max(map(max, h)))
    for d in (0, 8, 16, 22, 23, 24, 25, 26, 27):
        bills = [bill(e, d) for e in h]
        print(
            "omissions",
            d,
            "maximum",
            max(bills),
            "passing",
            sum(x <= 10624 for x in bills),
        )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--runs", type=Path)
    p.add_argument("--output", type=Path)
    p.add_argument("--read", nargs="*", type=Path, default=[])
    args = p.parse_args()
    run()
    for path in args.read:
        with path.open() as source:
            check(list(csv.reader(source)))
    if args.runs:
        rows = list(batch(args.runs))
        check(rows)
        if args.output:
            with args.output.open("x", newline="") as handle:
                csv.writer(handle, lineterminator="\n").writerows(rows)
