from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from math import ceil, comb
from pathlib import Path

from levels import activate

activate()
from activity_price import (
    BUDGET,
    FEES,
    activity,
    band,
    basis,
    plans,
    prices,
    quote,
    vertices,
)

assert __debug__
A1 = {15: 3582, 18: 4204, 21: 4205}
extra_cost = ceil(
    Q(1000421, 1000000)
    * 16
    * (Q(1441 * 1442, 2**30) + Q(1, 2**25))
    * 20000
    * sum(A1.values())
)
first_cost = ceil(
    Q(1000421, 1000000)
    * 16
    * (Q(1, 2**41) + 2 * Q(comb(64, 3), 2**35))
    * 220000
    * (8321 + 9419)
)
reserve = 9708 + extra_cost + first_cost


@cache
def slices(b, full):
    _fees, soft, _F = basis(full, b)
    g = defaultdict(int)
    for t in [*range(4), 22, 23, *range(27, 47), *range(48, 52), *range(53, 64)]:
        g[t] = 4236
    g[12] = g[13] = 6042
    g[52] = 1812
    g[26] = 3944
    g.update(A1)
    if b >= 3 and not full:
        g[24] = 4236
    for v in range(8) if full else [b]:
        for line in Path("slice-gains.log").read_text().splitlines():
            q = line.split()
            if len(q) != 12 or q[5] != "gain" or int(q[0]) != v:
                continue
            group = int(q[4])
            g[group] = max(g[group], int(q[6]))
    middle = [0, 0, 0, 1799, 4254, 6007, 7048, 7625, 7995]
    for y, n in soft.items():
        g[y] = max(g[y], middle[n])
    return g


@cache
def paid(A, full, a, ready):
    k = 1 if full else 2 if a == 8 else 0
    rows = []
    for u in range(16):
        j = 3 * (16 * a + u) % 512
        rows.append(quote(activity(A, 171 * (j - 2) % 512), band(j), k, ready))
    return [(m, sum(x)) for m, x in zip(FEES, zip(*rows, strict=True))]


@cache
def floor(A, full, a, ready, gain, restricted):
    return min(
        16 * (14336 - gain) * m + x
        for m, x in paid(A, full, a, ready)
        if not restricted or m <= 20000
    )


def price(A, full, b, x, mark, kind, gain):
    fee, _soft, _F = basis(full, b)
    z = prices_cached(A, full)
    a = x % 32
    y = x ^ 32

    def other(flag):
        v = z[a, flag, kind]
        if y in fee:
            v = min(v, z[a, flag, 9] + fee[y])
        if gain:
            v = min(v, floor(A, full, a, flag, gain, y in A1 and gain == A1[y]))
        return v

    u = other(mark)
    if x in fee:
        u = min(u, other(1) + fee[x])
    return u


prices_cached = cache(prices)


@cache
def group(A, full, b, x, flag, level, gain):
    return price(A, full, b, x, flag, level, gain)


def placement(A, full, b, live, early, i, T, m, e, one=False, safe=False, other=()):
    _fee, soft, F = basis(full, b)
    hard = T | {(28 + 8 * r + v) % 64 for r in live for v in range(8)} | {early}
    gains = slices(b, full)
    total = 0
    root = (16768 + 11 * i) // 256
    special = one and root == (16778 + 11 * i) // 256 and 55 <= root <= 81
    for x in F:
        y = x ^ 32
        gain = gains.get(y, 0)
        kind = soft.get(y, 0)
        if y in e:
            gain = max(gain, 8231)
            if BUDGET[2] < BUDGET[kind]:
                kind = 2
        if y in m:
            gain = max(gain, 7801)
            if BUDGET[1] < BUDGET[kind]:
                kind = 1
        if y in hard:
            kind = 9
        if special and y == 24:
            gain = max(gain, 9519)
        if safe and y in (52, 55):
            gain = max(gain, 8321 if y == 52 else 9419)
        for h in other:
            gain = max(gain, h.get(y, 0))
        total += group(A, full, b, x, int(x in hard), kind, gain)
    return total


def preliminary(A, full):
    results = []
    for b in range(8):
        verts = vertices(A, b)
        if not verts:
            if full:
                return []
            continue
        cur = []
        for live, early in plans(A, full, b):
            for i, T, m, e in verts:
                score = placement(A, full, b, live, early, i, T, m, e)
                cur.append((score, A, b, tuple(sorted(live)), early, i))
        if full:
            results.append(max(cur))
        else:
            results.extend(cur)
    if full and results:
        return [min(results)]
    return results
