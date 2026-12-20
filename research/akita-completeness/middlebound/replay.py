"""Reprice the six earlier misses, checking the original trial at every prefix."""
import subprocess
import sys
from pathlib import Path

from records import NAMES, ROOT, indices, read, support
from shifted_cosine import shifted, third_gain


def price_pairs(executable, data):
    raw = b"".join(pair.tobytes() for _, _, pair, _ in data)
    result = subprocess.run([executable], input=raw, stdout=subprocess.PIPE, check=True)
    return [tuple(map(int, line.split())) for line in result.stdout.splitlines()]


def compute(executable):
    data = list(read())
    refined = {name: {} for name in NAMES}
    for record, (linear, matching) in zip(data, price_pairs(executable, data), strict=True):
        name, r, pair, triple = record
        j = (3*r+1) % 512
        column = support.source.inputs(None, name)[0][j]
        gamma = support.source.GAMMA[name][r]
        assert j not in refined[name]
        refined[name][j] = list(shifted(column, gamma, linear, matching, third_gain(pair), triple))
    return refined


def report(executable):
    lines = (ROOT/"collective/support.log").read_text().splitlines()[1:-1]
    baseline = {row[0]: int(row[1]) for row in map(str.split, lines)}
    budget = support.T*support.N*support.UNIT
    assert baseline.keys() == support.source.DIRS.keys() and len(baseline) == 70
    assert {name for name, v in baseline.items() if v >= budget} == set(NAMES)
    assert support.TRIAL + support.T**4096 < support.F(1, 250)
    refined = compute(executable)
    print("fixed threshold", int(budget))
    print("history affected pairs old price new price margin")
    for name, changes in refined.items():
        assert len(changes) == len(indices(name)) == 128
        old = list(support.rows(name))
        new = list(support.rows(name, additional=changes))
        assert sum(old) == baseline[name]
        assert all(a <= b and (a == b or j in changes) for j, (a, b)
                   in enumerate(zip(new, old, strict=True)))
        assert sum(new) < budget
        print(name, len(changes), sum(old), sum(new), int(budget)-sum(new), flush=True)
        baseline[name] = sum(new)
    print("previous passes retained", len(baseline)-len(refined))
    print("under threshold including the zero root", sum(t < budget for t in baseline.values()))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    report(Path(sys.argv[1]).resolve())
