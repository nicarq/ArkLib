import json
import sys
from fractions import Fraction as Q
from math import factorial
from pathlib import Path

assert __debug__
UNIT = 1 << 80
BASE = Q(41, 100) ** 34
DELTA = Q(2, 65)
GAMMA = Q(993, 1000)
LOWER = GAMMA**204
for k in range(1, 5):
    LOWER *= Q(7, 8) + k * DELTA


def up(x):
    return -(-x.numerator // x.denominator)


def exponential(i):
    t = Q(i, 10000)
    z = sum(t**k / factorial(k) for k in range(12))
    y = z + 2 * t**12 / factorial(12)
    return int(z * UNIT), up(y * UNIT)


def transform(n, u, i, scale):
    values = (
        (Path(__file__).resolve().parents[1] / "l3" / f"direct{n + 2}.txt")
        .read_text()
        .splitlines()
    )
    lo, hi = exponential(i)
    factor = lo**50
    divisor = UNIT**50
    value = lo
    previous = 0
    for j, row in enumerate(values):
        t, p = map(int, row.split())
        assert t == 50 * j and previous <= p
        if j == 0:
            assert not p
            continue
        x = Q(p, 10**9) / u
        assert x**34 <= BASE + scale * Q(value, UNIT)
        value = value * factor // divisor
        previous = p
    assert previous == 512 * 10**9

    def terms(weight):
        return Q(
            up(
                sum((Q(hi, UNIT) ** (weight * d * d) for d in range(-8, 8)), Q(0))
                * UNIT
                / 16
            ),
            UNIT,
        )

    reference = terms(1) ** (32 * n) * terms(2) ** (96 * n)
    return BASE + scale * reference * Q(up(UNIT * Q(hi, UNIT) ** 1024), UNIT)


def verify():
    assert Q(1, 78) * 54 + DELTA * 10 == 1
    assert (Q(4, 5) * 432 + Q(48, 25) * 80) / 512 == Q(39, 40)
    assert 1 - 4 * DELTA >= Q(7, 8)
    assert 1 - DELTA * Q(19, 100) / Q(7, 8) >= GAMMA
    assert Q(114, 100) ** 34 / 78 > 1
    lower = 119
    for bound, r in (
        (130, 989),
        (200, 964),
        (500, 859),
        (1000, 683),
        (1500, 507),
        (1700, 437),
        (None, 410),
    ):
        assert lower * r**3 >= 114 * 1000**3
        if bound is not None:
            assert DELTA * (bound - 100) <= Q(7, 8) * Q(1000 - r, 10)
            lower = bound
    assert LOWER > Q(17, 100)
    a = transform(9, Q(4, 5), 61, Q(90, 100) / 2**469)
    b = transform(10, Q(48, 25), 53, Q(72, 100) / 2**447)
    mix = 54 * a / 78 + 10 * b * DELTA
    print(
        "reference scaled by 2^38",
        float(a * 2**38),
        float(b * 2**38),
        float(mix * 2**38),
    )
    assert max(a, b) * 2**38 < 1
    assert mix * 2**38 < Q(4, 5)
    for d in (1, 2, 4, 8):
        ref = d * mix**4
        assert ref * (1 << 147) <= Q(124, 125) * Q(17, 100)
        print(
            "classes", d, "charged in units of 2^-136", float(ref * 2**136 / Q(17, 100))
        )


def replay(path):
    digits = {
        n: [
            int(row.split()[1])
            for row in (
                Path(__file__).resolve().parents[1] / "l3" / f"direct{n + 2}.txt"
            )
            .read_text()
            .splitlines()
        ]
        for n in (9, 10)
    }
    unit = 9_600_000_000
    denominator = (390 * unit**34) ** 4
    maximum = count = 0
    maxrate = 0
    for line in path.open():
        _, e, *_ = json.loads(line)
        assert len(e) == 5904
        total = rate = 0
        for c in range(8):
            w = [1, 0, 0, 0, 0]
            for j in range(c, 512, 8):
                v = sum(e[j:5712:512]) + 224 * (80 <= j < 272)
                vals = digits[10 if j < 80 else 9]
                p = vals[min(len(vals) - 1, (v + 49) // 50)]
                rate += p
                scale, m = (5, 12) if j < 80 else (12, 5)
                term = m * max(41 * unit // 100, p * scale) ** 34
                for k in range(4, 0, -1):
                    w[k] += term * w[k - 1]
            total += 24 * w[4]
        assert rate <= 499200000000 or total * 100 >= 17 * denominator
        maximum = max(maximum, total)
        maxrate = max(maxrate, rate)
        count += 1
    print("records", count, "maximum mean direct price", Q(maxrate, 512 * 10**9))
    print(
        "maximum price divided by allowance",
        float(Q(maximum * 2**136, denominator) / (Q(17, 100) * Q(124, 125))),
    )


if __name__ == "__main__":
    verify()
    if len(sys.argv) > 1:
        replay(Path(sys.argv[1]))
