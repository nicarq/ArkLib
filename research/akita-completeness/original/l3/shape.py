"""Check colex inclusion, the quadratic comparison, and recorded pre-L2 matrices."""

import argparse
import ast
import csv
import hashlib
import subprocess
from fractions import Fraction as Q
from math import comb
from pathlib import Path

from shift import RATE, exponential_under

assert __debug__
HERE = Path(__file__).resolve().parent
TRACE = 34500000
SQUARE = 5700000000000
OP = 685000
V = Q(21, 80)
SITE = Q(123, 500)


def counts():
    bins = []
    leftover = 2**98
    for k in range(31, 0, -1):
        if leftover:
            n = max(i for i in range(k, 129) if comb(i, k) <= leftover)
            assert not bins or bins[-1][0] > n
            bins.append((n, k))
            leftover -= comb(n, k)
    assert not leftover and len(bins) == 30
    for i in range(32):
        cover = sum(comb(n - i, k - i) for n, k in bins if k >= i)
        assert cover <= SITE**i * 2**98
    print(
        "prefix",
        bins[0],
        "one-site probability",
        float(Q(sum(comb(n - 1, k - 1) for n, k in bins), 2**98)),
    )


def price():
    y = Q(710000)
    z = Q(OP, y)
    logbound = Q(335, 100)
    assert 0 < z < 1 and exponential_under(logbound, 32) * (1 - z) > 1
    determinant = TRACE / y + (logbound - z) * SQUARE / OP**2
    rate = (7500**2 / (V * y) - determinant) / 2
    assert exponential_under(RATE, 14) > 2 and rate > 161 * RATE
    print("negative log probability at least", float(rate))
    assert Q(101, 100) * Q(512, 2**161) < Q(1, 2**151)


def samples(base, batch, exe):
    roots = ast.literal_eval(
        (HERE.parent / "Roots.lean")
        .read_text()
        .split("#", 1)[1]
        .split("end", 1)[0]
        .strip()
    )
    files = sorted(base.glob("iid*/L2_n0_input.i8"))
    output = subprocess.check_output(
        [exe, *files], text=True, input=" ".join(map(str, roots)) + "\n"
    )
    for f, line in zip(files, output.splitlines(), strict=True):
        yield [
            batch,
            f.parent.name,
            hashlib.sha256(f.read_bytes()).hexdigest(),
            hashlib.sha256((f.parent / "L3_n0_input.i8").read_bytes()).hexdigest(),
            *line.split(),
        ]


def archives(base=None):
    stored = (HERE / "shape.csv").read_text()
    if base:
        data = []
        for batch, src in [("first", base.first), ("second", base.second)]:
            data += list(samples(src, batch, base.binary.resolve()))
        assert data == list(csv.reader(stored.splitlines()))
    for batch in ("first", "second"):
        data = [r for r in csv.reader(stored.splitlines()) if r[0] == batch]
        digests = (HERE / (batch + "_earlier.csv")).read_text()
        assert [(r[1], r[3]) for r in data] == [
            tuple(r[:2]) for r in csv.reader(digests.splitlines())
        ]
        assert len(data) == 48 and len({r[2] for r in data}) == 48
        a, b, c = map(max, zip(*(list(map(int, row[4:])) for row in data), strict=True))
        assert a <= TRACE and b <= SQUARE and c <= OP
        print(batch, "max trace, squared Frobenius, operator", a, b, c)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--first", type=Path)
    parser.add_argument("--second", type=Path)
    parser.add_argument("--binary", type=Path)
    args = parser.parse_args()
    counts()
    price()
    if any(vars(args).values()):
        assert all(vars(args).values())
        archives(args)
    else:
        archives()
