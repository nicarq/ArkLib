from bisect import bisect_left
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import accumulate, pairwise
from math import ceil, comb, isqrt
from os import environ
from pathlib import Path
from sys import path

HERE = Path(__file__).resolve().parent
SRC = Path(environ.get("SRC", HERE.parent)).resolve()
environ["SRC"] = str(SRC)
path.insert(0, str(SRC / "fiveactive"))

from costs import CAP, placements, profiles
from five_inputs import carried, full, t
from five_inputs import quote as q

if not __debug__:
    raise RuntimeError("Use assertions.")

DENSITY = F(1000030, 10**6)
EXCEPT = F(5, 10**12)
CREDIT_CUT = F(46, 100)
IMAGE_CUT = F(1, 2)


def combine(left, right):
    return [
        sum(comb(k, j) * left[j] * right[k - j] for j in range(k + 1))
        for k in range(len(left))
    ]


@cache
def split_moments():
    center = q.stats(0)[0]
    data = [
        (x + 1 - center, n) for x, n in zip(q.P[0], q.half_grid(), strict=True) if n
    ]
    return tuple(
        ceil(abs(F(sum(n * x**k for x, n in data), 16**64))) for k in range(25)
    )


@cache
def group_norms(group, halves, split, credit):
    copies = 2 if halves else 1
    mo = [1] + [0] * 24
    for i in group * copies:
        if credit:
            site = q.upper(i, halves or split)
        else:
            site = split_moments() if split else q.stats(i)[1]
        mo = combine(mo, site)
    return {k: q.root(DENSITY * mo[k], k) / copies for k in range(2, 25, 2)}


@cache
def norms(n, credit):
    entries = []
    for b, group in enumerate(q.blocks()):
        split = 29 <= b < 29 + n
        if split:
            assert group == (0,) * 8
        entries.append(group_norms(group, credit and b in q.BLOCKS, split, credit))
    return {k: q.ALPHA * sum(site[k] for site in entries) / q.G for k in entries[0]}


@cache
def cell(i, split):
    counts = q.half_grid() if split else q.COUNTS
    mass = sum(counts)
    rates = q.P[i]
    raw = [
        F(sum(n * x**k for n, x in zip(counts, rates, strict=True)), mass)
        for k in range(7)
    ]
    center = raw[1]
    mo = [
        sum(comb(k, j) * (-center) ** (k - j) * raw[j] for j in range(k + 1))
        for k in range(7)
    ]
    assert mo[:2] == [1, 0]
    return center + int(split), mo


@cache
def measure(cells, split):
    mu = F()
    mo = [F(1)] + [F()] * 6
    for i in cells:
        avg, site = cell(i, split)
        mu += avg
        mo = combine(mo, site)
    return mu, 1 + isqrt(ceil(mo[2])), mo


def baseline(n):
    groups = [measure(cells, 29 <= b < 29 + n) for b, cells in enumerate(q.blocks())]
    mu = sum(x for x, _, _ in groups)
    total = sum(w for _, w, _ in groups)
    gap = q.S - q.ALPHA * mu
    p = q.TRANS * q.BETA * mu / gap
    c = q.TRANS * q.BETA * q.S / q.ALPHA / gap
    assert 2 * p > c > 0 and q.G <= gap <= F(21, 20) * q.G
    y = F()
    for _, w, mo in groups:
        a = F(w, total)
        x = q.ALPHA / gap / a
        z = sum(mo[k] * x**k for k in range(2, 6)) + 5 * mo[6] * x**6
        assert z >= 0
        y += a * (p + c * z)
    guard = (norms(n, True)[24] / F(79, 100)) ** 24
    assert (1 - gap / (5 * q.S)) ** 4096 < F(1, 2**490)
    fee = DENSITY * y
    loss = guard + EXCEPT + F(1, 2**490)
    ppb = ceil((fee + loss) * t.PROB)
    print("split, center, weights", n, ceil(mu), total)
    print(
        "price and losses in 10^-15, baseline ppb",
        ceil(fee * 10**15),
        ceil(loss * 10**15),
        ppb,
    )
    return ppb


@cache
def half_quantile():
    cum = list(accumulate(q.half_grid()))
    result = [(1 + q.P[0][-1], q.MINP)]
    for p, z in reversed(list(pairwise(q.GRIDP))):
        k = bisect_left(cum, ceil(cum[-1] * (1 - z / DENSITY)))
        result.append((1 + q.P[0][k], p - z))
    return result


def multipliers(n, old):
    credit, image = norms(n, True), norms(n, False)
    ratio = F(1)
    for _, prev, r, d in q.join(old, q.denoms(credit), q.denoms(image)):
        ratio = max(ratio, min(r, 1 / (1 - CREDIT_CUT)) / prev)
        assert min(d, 1 / (1 - IMAGE_CUT)) <= min(prev, r)
    credit_loss = (credit[24] / CREDIT_CUT) ** 24 * 5 * q.TRANS * q.S / q.G
    image_loss = (image[24] / IMAGE_CUT) ** 24
    print(
        "credit and image norms in ppm",
        ceil(credit[24] * 10**6),
        ceil(image[24] * 10**6),
    )
    return ceil(ratio * 10**6), ceil(credit_loss * t.PROB), ceil(image_loss * t.PROB)


def positions(n, kind):
    groups = Counter()
    for j in range(8 * n):
        middle, high = (171 * (j - r) % 512 for r in (1, 2))
        dense = middle >= 448
        edge = dense or high >= 448
        counts = list(full.shape(high))
        counts[6] += 2 + dense
        counts[5] -= dense
        parts = (12,) + (2,) * 5 if kind == "pairs" else (13, 3, 3, 3)
        parts += (1,) * (2 - dense) if edge else (2,)
        groups[tuple(counts), parts, dense] += 1
    old = placements(kind)
    assert all(m <= old[0, c, p, d, False] for (c, p, d), m in groups.items())
    return groups


@cache
def extra(kind, even, counts, parts, dense, n):
    data = profiles(kind, counts, parts, dense, even)
    values = t.tops([a for a, _, _ in data], CAP)
    centers = t.tops([h for _, _, h in data], t.HI - carried.ORIGIN)
    total = F()
    for mass, x, z, w, h, r in q.join(
        values, centers, q.quantile(0), half_quantile(), q.denoms(norms(n, True))
    ):
        ratio = (x / t.ceiling(0, max(t.LO, carried.ORIGIN + z))) ** 4
        total += mass * max(0, h - w) * r * max(F(), ratio - 1)
    return total * q.TRANS * t.BETA * t.PROB / q.G


def report():
    q.schedule()
    assert DENSITY >= F(10**10, 10**10 - 15) * F(2**32, q.Q) ** 1280
    assert F(4, 10**12) + F(1, 2**63) + F(1, 2**90) + F(1, 2**2000) < EXCEPT
    old = q.denoms(q.total_cost(True))
    whole = baseline(0)
    assert whole + 267920 == 3960610
    for n in (1, 4):
        base = baseline(n)
        ratio, loss, guard = multipliers(n, old)
        print(
            "multiplier in ppm, extra D and joint tails in ppb",
            ratio,
            loss,
            guard,
            flush=True,
        )
        amendments = []
        for kind in ("pairs", "triple"):
            for even in (False, True):
                charge = sum(
                    m * extra(kind, even, *g, n) for g, m in positions(n, kind).items()
                )
                amendments.append(ceil(charge))
        print(
            "cell corrections in ppb, pairs then triples, general then even",
            *amendments,
        )
        if n == 1:
            assert ceil(F(ratio, 10**6) * 267920) + loss + amendments[0] == 271307
            assert base + 267920 + guard + amendments[0] == 3963555
        total = base + guard + max(amendments) + 292500
        print("joint ppb with 292500", total)
        assert total <= 4000000


if __name__ == "__main__":
    report()
