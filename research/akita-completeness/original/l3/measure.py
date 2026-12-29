"""Replay the Z₂ offset and operator checks on recorded summaries or live fixtures."""

import argparse
import ast
import csv
import hashlib
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent


def record(runs, binary):
    cosines = ast.literal_eval(
        (HERE.parent / "Roots.lean")
        .read_text()
        .split("#", 1)[1]
        .split("end", 1)[0]
        .strip()
    )
    for path in sorted(runs.glob("iid*/L3_n0_input.i8")):
        data = subprocess.check_output(
            [binary, path.parent], text=True, input=" ".join(map(str, cosines)) + "\n"
        )
        yield [
            path.parent.name,
            hashlib.sha256(path.read_bytes()).hexdigest(),
            *data.split(),
        ]


def check(rows, base):
    with base.open() as f:
        keys = [row[:2] for row in csv.reader(f)]
    assert len(keys) == 48 and sorted(keys) == sorted([row[:2] for row in rows])
    caps = [
        max(x) for x in zip(*(list(map(int, row[2:])) for row in rows), strict=True)
    ]
    print("recordings", len(rows), "opening, high, sum", caps[:3])
    assert len(caps) == 11 and caps[0] <= 6750
    for i in range(4):
        slope, energy = caps[3 + 2 * i : 5 + 2 * i]
        assert slope <= 1000 and energy <= 4500**2
        print(i + 10, "spectral sum, squared fixed norm", slope, energy)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    parser = argparse.ArgumentParser()
    parser.add_argument("--runs", type=Path)
    parser.add_argument("--binary", type=Path)
    parser.add_argument("--batch", choices=("first", "second"))
    parser.add_argument("--save", type=Path)
    args = parser.parse_args()
    if args.runs:
        assert args.binary and args.batch
        samples = list(record(args.runs, args.binary.resolve()))
        check(samples, HERE / (args.batch + "_z.csv"))
        if args.save:
            with args.save.open("x", newline="") as f:
                csv.writer(f, lineterminator="\n").writerows(samples)
    else:
        for batch in ("first", "second"):
            with (HERE / (batch + "_earlier.csv")).open() as f:
                check(list(csv.reader(f)), HERE / (batch + "_z.csv"))
