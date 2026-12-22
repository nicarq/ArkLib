import json
from bisect import bisect_right
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import pairwise
from math import ceil, isqrt
from os import environ
from pathlib import Path

from charged_profiles import DENSITY, carried, columns, curves, pm, t
from spread import probabilities

quote = pm.quote
C, P, BANDS = json.loads(Path(environ["TARIFF"]).read_text())
ROOT = Path(environ["TMPDIR"])
PPB = 10**9
LOW, HIGH = 2050, 7600
POINT = F(204, 10**12)
GRID = tuple(range(200, 1001, 50)) + (1100, 1250, 1400, 1557)
MIDDLE = 620
SCALE = 1500


@cache
def knots(i, split):
    if split:
        assert i == 0
        return t.tariff(i)
    m = t.M[i]
    end = 76272
    best = [(0, 1)] * (end + 1)
    for e in range(LOW, HIGH + 1):
        w = m * (P[i][e] - 1)
        s = 19264 + 4816 * (i < 2) + 224 * (i in (1, 2)) + m * (e + 1) - 1
        lo = bisect_right(C, 3 * w // 5)
        for j in range(lo, min(len(C), (end + s + 49) // 50 + 1)):
            k = 50 * j - 49 - s
            assert 1557 < k <= end
            a, b = 5 * C[j] - 3 * w, 5 * w
            l, r = best[k]
            if a * r > l * b:
                best[k] = a, b
    jumps = []
    prev = 0
    for k, (a, b) in enumerate(best):
        if a == 0:
            continue
        n = 1 + isqrt(isqrt((a * 25000 * 10**32 - 1) // (37 * b)))
        assert (n - 1) ** 4 * 37 * b < a * 25000 * 10**32 <= n**4 * 37 * b
        if n > prev:
            jumps.append((k, n))
            prev = n
    ans = [(h, F(min((k - h) * 10**12 // n for k, n in jumps), 10**4)) for h in GRID]
    assert all(a >= b > 0 for (_, a), (_, b) in pairwise(ans))
    print("knots", i, len(jumps), *(int(10000 * z) for _, z in ans), flush=True)
    return ans


def rate(i, y, split):
    h = max(296, y) if split else y
    for (u, a), (v, b) in pairwise(knots(i, split)):
        if u <= h <= v:
            return a + (b - a) * (h - u) / (v - u)
    raise ArithmeticError


@cache
def guard():
    return quote.denoms(pm.norms(4, True))


@cache
def column(i, key, split, weak):
    plain, opening, heights = curves(*key)
    curve = plain if weak or i >= 2 else opening
    value = F()
    for p, w, r, x, z in quote.join(pm.weights(i, split), guard(), curve, heights):
        h = carried.ORIGIN + z
        if weak:
            q = (x + max(0, h - MIDDLE)) / SCALE
        else:
            q = x / rate(i, h, split)
        value += p * w * t.up(r * max(0, q**4 - 1), 10**12)
    return PPB * quote.TRANS * t.BETA * value / quote.G


@cache
def mass_rate(p):
    amount = F()
    for a, w, r in quote.join(pm.weights(1, False), guard()):
        part = min(a, p)
        amount += part * w * r
        p -= part
        if p == 0:
            break
    assert p == 0
    return PPB * 16 * quote.TRANS * amount / (quote.G * 10**6)


def surcharge():
    cdf, limits = probabilities()
    marks = [0, 6000, 6250, 6500, 6750, 7000, 7500, 14336]
    table = {0: [0] * 10}
    for line in (ROOT / "weak.log").read_text().splitlines():
        cap, scale, *values = map(int, line.split())
        assert scale == SCALE and len(values) == 8
        table[cap] = [0, *values, 0]
    value = F()
    for a, b in pairwise(marks):
        fee = F()
        for k in range(1, 9):
            shift = table[b][k] - table[b][k + 1] - table[a][k] + table[a][k + 1]
            if shift > 0:
                fee += shift * mass_rate(min(cdf[a], limits[k]))
        print("fee", a, b, ceil(fee), flush=True)
        value += fee
    return value


def exceptions():
    loss = pm.losses() + POINT
    mask = (
        (quote.CDF[LOW - 1] + quote.MASS - quote.CDF[HIGH])
        * 2400
        * DENSITY
        / quote.MASS
    )
    fixed = F(1, 2**48)
    total = (loss + mask + fixed) * 5 * PPB * t.S * quote.TRANS / quote.G
    print(
        "exceptions ppb", ceil(total), "cell loss per quadrillion", ceil(10**15 * mask)
    )
    return total


def total(omitted):
    out = Counter()
    for j, i, key in columns(omitted):
        weak = 96 <= j < 112
        name = "weak" if weak else ("split" if j < 32 else i)
        out[name] += column(i, key, j < 32, weak)
    if not omitted:
        for k, v in out.items():
            print("column price", k, ceil(v), flush=True)
    return sum(out.values())


def main():
    assert __debug__
    assert DENSITY == quote.DENS == t.DENSITY
    assert DENSITY >= F(251, 250) * F(2**32, t.Q) ** (44 * 512 + 12 * 128)
    assert all(a == list(b) for a, b in zip(P, t.P, strict=True))
    assert list(BANDS) == [i for j, i, key in columns(set())]
    print("density", DENSITY, "gamma", quote.TRANS, "beta", t.BETA, "gap", quote.G)
    print("guard ppm", *(ceil(10**6 * pm.norms(4, f)[24]) for f in (False, True)))
    opening = surcharge()
    print("opening surcharge", ceil(opening))
    fees = opening + exceptions()
    base = total(set())
    print("before surcharge and exceptions", ceil(base))
    print("total response ppb", ceil(base + fees), flush=True)
    worst = 0
    for a in range(60):
        omitted = {r for r in (a - 4, a) if 0 <= r <= 55}
        p = ceil(total(omitted) + fees)
        worst = max(worst, p)
        print("skip", a, p, flush=True)
    print("worst response ppb", worst, flush=True)
    assert ceil(base + fees) == 62060 and worst == 86105


if __name__ == "__main__":
    main()
