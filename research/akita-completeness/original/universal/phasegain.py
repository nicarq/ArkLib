import sys
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import ceil
from pathlib import Path

sys.path.extend(
    str(Path(__file__).resolve().parents[1] / name)
    for name in ("l3", "terminal", "rank")
)
import cohort
from certificate import P, cos_range, power_up, up
from maskgrade import G2, grades, six
from scorewide import ONE, F, exp2up, high

assert __debug__
S = cohort.S


def check():
    g = [(((i + 8) // 16 + 8) % 16 - 8) ** 2 for i in range(256)]
    assert sum(x * cos_range(4 * i)[1] for i, x in enumerate(g)) <= -13 * 256 * P
    for k in (1, 2):
        assert sum(
            cos_range(2 * k * (2 * i - 15))[0] for i in range(16)
        ) >= 16 * P * G2 ** (k * k)
    assert cohort.c.G == Q(993612, 10**6)
    assert sum(len(block) for block in groups()) == 1024


def gains(b):
    return tuple(
        int(224 * 26 * G2 ** (62 * m - row[0]))
        for m, row in [(5, grades[b]), (6, six[b])]
    )


@cache
def groups():
    table = {}
    for p in range(1024):
        cells = [1024 * r + p for r in range(12)]
        used = [i for i in cells if i // 16 % 3 == 0 and i // 48 not in range(129, 141)]
        group = tuple(i // 1024 for i in used)
        j = (3 * p + 1) % 512
        table.setdefault(group, []).append(
            (0 if j < 80 else 1 if j < 240 else 2, int(p < 192 or p >= 704))
        )
    assert list(table) == [(0, 3, 6, 9), (2, 5, 8, 11), (1, 4, 7, 10), (0, 3, 9)]
    assert [len(v) for v in table.values()] == [160, 336, 336, 192]
    return list(table.values())


@cache
def moments(d):
    x = cohort.overlap(d)
    v = cohort.quantile(d, 1)
    return [
        (up(cohort.G(i) + 3 * cohort.G(2 * i), 4), y)
        for i, y in zip(x[1:], v[1 : cohort.N + 1], strict=True)
    ]


@cache
def cell(q, d):
    assert q >= 0
    t = Q(693148, 10**6) * q
    r = Q(exp2up(q), ONE) - 1 - Q(693147, 10**6) * q
    assert r >= 0
    return [P + ceil(P * (t * a / S + r * Q(b, S) ** 2)) for a, b in moments(d)]


@cache
def cost(vals, d):
    top = sum(w * q for q, w in vals)
    if d == 0:
        return top
    out = [P] * cohort.N
    for q, w in vals:
        z = cell(q, d)
        out = [up(x * power_up(y, w), P) for x, y in zip(out, z, strict=True)]
    total = sum(x << (cohort.N - j) for j, x in enumerate(out, 1)) + up(
        exp2up(top) * P, ONE
    )
    return Q(high(total, P << cohort.N), F)


def price(b, rates, budget, weights=(19, 32, 32, 17)):
    assert sum(weights) == 100 and min(weights) > 0 and 0 < budget <= 1
    d = gains(b)
    total = Q(0)
    for i, (w, group) in enumerate(zip(weights, groups(), strict=True)):
        t = budget * w / 100
        vals = tuple((rates[r] * d[p] / t, n) for (r, p), n in Counter(group).items())
        total += t * cost(vals, 2 if i < 3 else 1)
    return total


if __name__ == "__main__":
    check()
    for b in [5, 15, 45, 90, 150]:
        rates = tuple(Q(x, 10**6) for x in [80, 35, 20])
        bound = price(b, rates, Q(3, 10))
        print(b, gains(b), float(bound), flush=True)
        assert bound < 15
