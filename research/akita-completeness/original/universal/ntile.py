import json
import sys
from collections import Counter
from decimal import Decimal as D
from fractions import Fraction as F
from functools import cache
from itertools import pairwise
from math import ceil

from nanchored import K, powceil, raw
from ncjoint import L, exp, marks, w
from ngradetail import bits, get, indices, knots, limit, norm, offsets, profiles

assert __debug__
Q = 163
CUT = 178


@cache
def bounds(side, b, c, g):
    if g == 8 or g == 0:
        rs = (
            ({23: (1, 2, 4, 6, 9, 12), 29: (1, 2, 3, 4, 6, 9)} if g == 0 else profiles)[
                side
            ]
            if b
            else (1,)
        )
        data = [get(side, r, g == 0) for r in rs]
        legs = list(zip(*(z[0] for z in data)))
        rawdata = [z[1] for z in data]
    else:
        rs = ({23: (1, 2, 4, 6, 8, 12), 29: (1, 2, 4, 10)})[side] if b else (1,)
        data = [raw(side, r) for r in rs]
        legs = list(zip(*(z[0] for z in data)))
        rawdata = [
            {n: [a[2 * (g - 5)] for a in v] for n, v in z[1].items()} for z in data
        ]
    ix = indices(legs)
    kinds = [legs[ix.index(i)] for i in range(max(ix) + 1)]
    out = []
    totals = [0] * len(knots)
    for i, entry in enumerate(kinds):
        row = []
        for h, n in enumerate(knots):
            tests = [
                [norm(b, c, r) * z for z in ref[str(n)][p]]
                for p, r, ref in zip(entry, rs, rawdata)
            ]
            U = [min(y) << (K - 320) for y in zip(*tests)]
            totals[h] += ix.count(i) * limit(U)
            row.append(U)
        out.append(tuple(zip(*row)))
    return ix, out, [min(v, 1 << K) for v in totals]


def hull(points):
    upper = []
    for x, y in points:
        if upper and y <= upper[-1][1]:
            continue
        while len(upper) > 1:
            a, b = upper[-2]
            u, v = upper[-1]
            if (v - b) * (x - u) > (y - v) * (u - a):
                break
            upper.pop()
        upper.append((x, y))
    return [(F(v - b, u - a), u - a) for (a, b), (u, v) in pairwise(upper)]


def endpoint(rows):
    base = 0
    edges = []
    for weight, count, row in rows:
        base += row[0] * count
        edges.extend(
            (s, l * count) for s, l in hull(zip((a * weight for a in offsets), row))
        )
    edges.sort()
    out = []
    budget = 0
    for m in range(1, 108):
        top = marks(m)
        while edges and budget + edges[-1][1] <= top:
            s, l = edges.pop()
            base += s * l
            budget += l
        out.append(ceil(base + (top - budget) * (edges[-1][0] if edges else 0)))
    return out


def ceilings(side, b, c, g, profile):
    ix, prices, M = bounds(side, b, c, g)
    groups = Counter(
        (ix[k], w(k), profile[((3 * k + 2) % 512) // 8]) for k in range(512)
    )
    out = {}
    for q in range(1, Q + 1):
        rows = []
        for (i, weight, inc), count in groups.items():
            row = []
            for cost in prices[i]:
                y = sum(
                    delta * min(1 << (K - q), test) for delta, test in zip(inc, cost)
                )
                row.append(-(-y >> (K - q)))
            rows.append((weight, count, row))
        out[q] = endpoint(rows)
    return out, M


def one(profile, den, n, side, b, c, g, t):
    costs, M = ceilings(side, b, c, g, profile)
    actual, prior = ceilings(side, b, c, 0, profile)
    j = knots.index(n)
    U = M[j]
    bins = Counter()
    running = [0] * (Q + 2)
    for m in range(1, 108):
        x = min(Q, CUT - b - m)
        hard = actual[x][m - 1] if x > 0 else 0
        for q in range(1, Q + 2):
            y = hard if q == Q + 1 else min(hard, costs[q][m - 1])
            running[q] = max(running[q], y)
            bins[running[q]] += 1 << (K - m + int(m == 107) - min(Q, q))
    assert sum(bins.values()) == 1 << K
    rootmass = D(0)
    for x, v in sorted(bins.items(), reverse=True):
        if not U:
            break
        rootmass += min(U, v) * exp(L * x * g * t.denominator / (8 * t.numerator * den))
        U -= min(U, v)
    y = powceil(ceil(rootmass * c / 2**b), 8, g)
    return y, D(c * prior[j]) / 2 ** (K + b)


def cost(profile, den, n, b, g, t=F(617, 900)):
    assert len(profile) == 64 and all(
        len(u) == len(knots) and all(isinstance(x, int) and x >= 0 for x in u)
        for u in profile
    )
    assert den > 0 and t > 0 and g in (5, 6, 7, 8)
    sides = [(23, 10), (29, 5)] if b else [(29, 1)]
    scores = [one(profile, den, n, s, b, c, g, t) for s, c in sides]
    return bits(D(sum(y for y, _ in scores)) / 2**K), bits(sum(z for _, z in scores))


if __name__ == "__main__":
    for path in sys.argv[1:]:
        with open(path) as src:
            x = json.load(src)
        print(
            path,
            *cost(tuple(map(tuple, x["inc"])), x["den"], x["n"], x["b"], x["g"]),
            flush=True,
        )
