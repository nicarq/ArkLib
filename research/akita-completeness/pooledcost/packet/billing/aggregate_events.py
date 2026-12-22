import json
from fractions import Fraction as Q
from math import ceil
from pathlib import Path

from event_prices import verify as f0
from mark_prices import P
from mark_prices import verify as marks

assert __debug__
CAP = 14336
TOT = 7130966
BASE = CAP * 1024
SELECT = Q(5000000001, 5000000000)
EX = Q(1000421, 10**6) * (
    3 * Q(1, 2**128) + 218 * Q(1, 2**289) + Q(1, 2**244) + 3 * Q(1, 2**95)
)


def layouts():
    g = {3 * c % 64 for c in range(153, 184)}
    groups = [{(28 + 8 * k + j) % 64 for j in range(8)} for k in range(8)]
    assert len(g) == 31 and len(set.union(*groups)) == 64
    sizes = [len(g & y) for y in groups]
    assert sizes == [6, 3, 3, 3, 2, 4, 5, 5]
    assert {r for r in range(60) if r % 8 == 5} == set(range(5, 55, 8))
    assert groups[5].isdisjoint({22, 23})
    for i in range(1024):
        t = {3 * (16768 + 11 * i + j) % 64 for j in range(11)}
        assert len(t) == 11 and all(len(t & y) <= 3 for y in groups)
    for i in range(8):
        for j in range(i):
            x, y = sorted((groups[i], groups[j]), key=lambda z: len(g & z))
            assert len(x & g) <= 5 and y - g and x.isdisjoint(y)
    print("F0 overlaps", sizes, "guaranteed additional groups", 31 - 5 - 7)


def middle():
    prices = []
    for a in Path("../certificate/knots.log").read_text().splitlines():
        h, _old, b = map(int, a.split()[:3])
        prices.append((224 * h, Q(b, 10**6)))
    assert len(prices) == 32
    return prices + [(28672, Q(0))]


def result():
    layouts()
    marked = marks()
    fs = f0()
    shared = []
    for row in zip(*fs, strict=True):
        assert len({k for k, _ in row}) == 1
        shared.append((row[0][0], max(x for k, x in row)))
    answer = []
    for p in P:

        def pick(a, p=p):
            return min(a, key=lambda t: t[0] * p + SELECT * t[1])

        t1, t2, t3 = [pick(x) for x in zip(*marked, strict=True)]
        t4 = pick(shared)
        mx, mh = min(middle(), key=lambda t: t[0] * p + t[1])
        a = 16 * (8 * t1[0] + t2[0] + 7 * t3[0])
        b = 16 * (8 * t1[1] + t2[1] + 7 * t3[1])
        options = [(0, Q(TOT))]
        for s in [0, 19]:
            remaining = 16 * (48 - s)
            amount = a + s * 16 * t4[0]
            excess = (b + s * 16 * t4[1]) * SELECT + BASE * EX
            options.append((amount + remaining * CAP, excess))
            options.append((amount, excess + TOT - (1024 - remaining) * 4817))
        u, v = min(options, key=lambda t: t[0] * p + t[1])
        u, v = Q(u), Q(v)
        low = ceil(u + v / p)
        m = 512 * (mx + mh / p)
        joint = ceil(u + v / p + m)
        assert v > 0 and low > u and joint > u + 512 * mx
        print(
            "mass",
            p,
            "low",
            low,
            "middle",
            ceil(m),
            "joint",
            joint,
            "T1/B1/T0/F0",
            [round(x[0]) for x in (t1, t2, t3, t4)],
        )
        answer.append(
            [str(p), low, ceil(m), joint, str(u), str(v), str(mx * 512), str(mh * 512)]
        )
    Path("events.json").write_text(json.dumps(answer))


if __name__ == "__main__":
    result()
