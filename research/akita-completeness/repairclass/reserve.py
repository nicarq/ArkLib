import sys
from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import ceil, comb, isqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "signed"))
import quote as q

if not __debug__:
    raise RuntimeError("Use assertions.")

SELECT = F(1003291, 10**6)
DENSITY = F(1003321, 10**6)
GUARD = F(79, 100)
LOSS = F(1, 2**59) + F(1, 2**2000)
NORM = F(216700, 10**6)


@cache
def data(i):
    rates = q.P[i]
    mean = F(sum(p * c for p, c in zip(rates, q.COUNTS, strict=True)), q.MASS)
    centered = [(x - mean, c) for x, c in zip(rates, q.COUNTS, strict=True) if c]
    assert rates[0] <= mean and ceil(mean) == q.stats(i)[0]
    return mean, [sum(w * x**k for x, w in centered) / q.MASS for k in range(7)]


@cache
def group(cells):
    moment = [F(1)] + [F(0)] * 6
    for i in cells:
        _, site = data(i)
        assert site[:2] == [1, 0]
        moment = [
            sum(comb(k, j) * moment[j] * site[k - j] for j in range(k + 1))
            for k in range(7)
        ]
    weight = isqrt(ceil(moment[2])) + 1
    assert (weight - 1) ** 2 <= ceil(moment[2]) < weight**2
    return weight, moment


def formula():
    q.schedule()
    assert DENSITY >= SELECT * F(2**32, q.Q) ** 1280
    assert 600 * SELECT * F(1, q.Q**64) < F(1, 2**2000)
    groups = Counter(q.blocks())
    assert sum(groups.values()) == 39
    mu = sum(n * sum(data(i)[0] for i in cells) for cells, n in groups.items())
    g = q.S - q.ALPHA * mu
    t = q.ALPHA / g
    p = q.TRANS * q.BETA * mu / g
    c = q.TRANS * q.BETA * q.S / q.ALPHA / g
    assert 2 * p > c > 0
    assert q.G <= g and 1 - (1 - GUARD) * q.G / g <= F(4, 5)
    print("ceil center and remaining budget", ceil(mu), ceil(g))
    entries = [(n, *group(cells)) for cells, n in groups.items()]
    scale = sum(n * s for n, s, x in entries)
    a = [
        sum(n * F(s, scale) * (t * scale / s) ** r * x[r] for n, s, x in entries)
        for r in range(7)
    ]
    assert a[0] == 1 and a[1] == 0
    assert all(
        sum(x[k] * (t * scale / s) ** k for k in range(2, 6))
        + 5 * x[6] * (t * scale / s) ** 6
        >= 0
        for _, s, x in entries
    )
    y = DENSITY * (p + c * (sum(a[2:6]) + 5 * a[6]))
    assert q.total_cost(True)[24] <= NORM
    tail = (NORM / GUARD) ** 24
    retry = (1 - F(1, 5) * g / q.S) ** 4096
    assert retry < F(1, 2**490)
    print("weight sum and moments in 10^-12", scale, *(ceil(v * 10**12) for v in a[2:]))
    print(
        "fee and exceptions in 10^-15",
        ceil(y * 10**15),
        ceil((tail + LOSS + retry) * 10**15),
    )
    total = ceil((y + tail + LOSS + retry) * 10**9)
    print("joint reference and room in ppb", total, 4_000_000 - total)
    assert total == 3704842
    return total


if __name__ == "__main__":
    formula()
