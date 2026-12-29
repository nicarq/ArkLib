"""Bound L5 range failure from the histograms of physical coefficient magnitudes."""

import argparse
import csv
import hashlib
import sys
from collections import Counter
from fractions import Fraction as Q
from math import ceil, isqrt
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "l3"))
from certificate import P, cos_range, power_up, root_up, up

M = 1024
R = Q(123, 125)
ALPHA = Q(7115, 10000)
LIMIT = Q(29, 10000)


def spectral():
    cosh = [(R**k + R**-k) / 2 for k in range(65)]
    magnitudes = [ceil(h * h * P * P) for h in cosh]
    kernels = []
    basis = []
    for j in range(M // 2 + 1):
        h = cos_range(j, M)[1]
        den = (1 + R * R) * P**2 - 2 * R * h * P
        lower = isqrt(den // 1)
        assert lower > 0
        kernels.append((1 if j in (0, M // 2) else 2) * up(P**2, lower))
        basis.append(
            [
                root_up(x - (P - cos_range(j * 2 * k, M)[1]) * P // 2)
                for k, x in enumerate(magnitudes)
            ]
        )
    return list(zip(kernels, basis, strict=True))


def histogram(src):
    assert len(src) == 7 * 128 * 128 and max(map(abs, src)) <= 64
    for j in range(128):
        counts = Counter(
            abs(src[(128 * i + j) * 128 + k]) for i in range(7) for k in range(128)
        )
        yield [counts[a] for a in range(65)]


def price(hist, table):
    total = 0
    assert len(hist) == 128
    for row in hist:
        assert len(row) == 65 and min(row) >= 0 and sum(row) == 896
        total += sum(
            k * power_up(up(sum(map(int.__mul__, row, b)), 896), 217) for k, b in table
        )
    return 128 * (R**2016 + R**2081) * total / (M * P**2 * ALPHA**7)


def sweep(path, table, out):
    files = sorted(path.glob("iid*/L5_n0_input.i8"))
    assert len(files) == 48
    for f in files:
        blob = f.read_bytes()
        hist = list(histogram(memoryview(blob).cast("b")))
        loss = price(hist, table)
        out.append([f.parent.name, hashlib.sha256(blob).hexdigest(), ceil(loss * P)])
        print(f.parent.name, f"{float(loss):.10f}", flush=True)


def summary(rows):
    prices = [Q(int(x), P) for _, _, x in rows]
    assert len(prices) == 48 and min(prices) > 0
    print(
        "L5",
        len(prices),
        "sources,",
        sum(p <= LIMIT for p in prices),
        "below limit, max",
        float(max(prices)),
    )


def main(args):
    if not __debug__:
        raise ValueError("enable assertions")
    table = spectral()
    assert len(table) == 513 and all(b[0] == P for _, b in table)
    for f in args.read:
        with f.open() as data:
            rows = list(csv.reader(data))
        summary(rows)
    if args.sample:
        with args.sample.open() as data:
            hist = [list(map(int, row)) for row in csv.reader(data)]
        loss = price(hist, table)
        print("L5 sample price", float(loss))
        assert loss < LIMIT
    if args.runs:
        rows = []
        sweep(args.runs, table, rows)
        summary(rows)
        if args.output:
            with args.output.open("x", newline="") as file:
                csv.writer(file, lineterminator="\n").writerows(rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--runs", type=Path)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--sample", type=Path)
    parser.add_argument("--read", nargs="*", default=[], type=Path)
    main(parser.parse_args())
