import argparse
import random
from fractions import Fraction as F
from functools import cache
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory

import dense
import physical
from shared import _read

assert __debug__


def ranks(n, k, r, m):
    if k == 0:
        return [1]
    if r == 0:
        return [0] * (k + 1)
    if r == comb(n, k):
        return [comb(min(n, m), i) * comb(max(n - m, 0), k - i) for i in range(k + 1)]
    if n <= m:
        return [0] * k + [r]
    c = comb(n - 1, k)
    a = ranks(n - 1, k, min(r, c), m)
    if r > c:
        for i, s in enumerate(ranks(n - 1, k - 1, r - c, m)):
            a[i] += s
    return a


@cache
def ways(n, t):
    return sum(comb(n, i) for i in range(n + 1) if abs(n - 2 * i) <= t)


def gate(size, m, t):
    x = ranks(128, 31, size, m)
    assert sum(x) == size
    s = sum(
        a * b * ways(i + j, t) * ways(62 - i - j, t)
        for i, a in enumerate(x)
        for j, b in enumerate(x)
    )
    return F(s, 2**258) ** 3


def accepted(rows, n, m, t):
    if any(any(row[n:]) for row in rows):
        return False
    return all(
        abs(sum(sum(row[start : min(n, start + m)]) for row in rows[j::3])) <= t
        for j in range(3)
        for start in range(0, n, m)
    )


def replay(work, groups):
    dense.run(work, 0, groups)
    counts = _read(work / "counts.i32", "i")[: groups * 16]
    rng = random.Random(386)

    def masks():
        return [physical.later(rng.getrandbits(129)) for _ in range(6)]

    samples = []
    for j in range(groups):
        samples.append((masks(), sum(counts[j * 16 : j * 16 + 16])))
        for _ in range(16):
            masks()
    for n, m in [(128, 128), (128, 64), (126, 63)]:
        for t in range(4, 9):
            keep = [v for a, v in samples if accepted(a, n, m, t)]
            print(
                "support",
                n,
                "width",
                m,
                "limit",
                t,
                "kept",
                len(keep),
                "cost",
                sum(keep),
                "empirical difference",
                F(len(keep) * 16 - sum(keep), 16 * groups),
            )


def masses():
    for n, m in [(128, 128), (128, 64), (126, 63)]:
        for t in range(4, 9):
            g = gate(min(2**98, comb(n, 31)), m, t)
            print(
                "support", n, "width", m, "limit", t, "mass floor x10^9", int(g * 10**9)
            )
    assert F(88201303, 10**9) < gate(comb(126, 31), 63, 6) < F(88201304, 10**9)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--groups", type=int, default=0)
    args = parser.parse_args()
    masses()
    if args.groups:
        with TemporaryDirectory() as temp:
            replay(Path(temp), args.groups)
