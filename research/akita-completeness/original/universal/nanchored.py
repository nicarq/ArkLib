import json
import sys
from collections import Counter
from decimal import Decimal as D
from functools import cache
from math import ceil

from ncjoint import W, coeff, run
from ngradecut import restrict
from ngradetail import bands, bits, indices, knots, limit, merge, norm, w

assert __debug__
K = 384
slopes = tuple(range(0, 3100, 100)) + (3500, 4000, 5000, 6000, 7000, 8000, 10000)


@cache
def raw(side, r):
    with open(f"nanc{29 if r == 1 else side}-{r}.json") as f:
        slots, _, data = json.load(f)
    return indices(slots), data


def root(x, n):
    assert n > 0 and x >= 0
    h = 1 << ((x.bit_length() + n - 1) // n)
    while True:
        z = ((n - 1) * h + x // h ** (n - 1)) // n
        if z >= h or z == 0:
            break
        h = z
    if x == 0:
        return 0
    return h + (h**n < x)


def powceil(x, n, d):
    return root(-(-(x**n << (K * d)) >> (K * n)), d)


def table(side, rs, b, c, g):
    slots = list(zip(*(raw(side, r)[0] for r in rs)))
    ix = indices(slots)
    kinds = [slots[ix.index(i)] for i in range(max(ix) + 1)]
    h = [(norm(b, c, r), raw(side, r)[1]) for r in rs]
    counts = [sum(w(j) for j, k in enumerate(ix) if k == i) for i in range(len(kinds))]
    M = {}
    S = {}
    for n in knots:
        u = [(a, v[str(n)]) for a, v in h]
        mm = 0
        rows = []
        for i, k in enumerate(kinds):
            values = []
            for z in (0, 1):
                options = [
                    [a * t for t in x[j][2 * (g - 5) + z]] for j, (a, x) in zip(k, u)
                ]
                values.append([min(row) << (K - 320) for row in zip(*options)])
            mm += ix.count(i) * limit(values[0])
            rows.append([-(-x >> (K - 160)) for x in values[1]])
        M[n] = min(1 << K, mm)
        S[n] = rows
    return M, run(S, 11500, counts=counts)


def trim(cp, true, b, top, lim, g):
    cap = (top * top - 11500**2) * W
    bins = Counter()
    U = 149
    ceiling = [0] * (U + 2)
    for m in range(1, 108):
        q = restrict(m, b)
        capm = min(cap, true[q][m - 1]) if q > 0 else 0
        t = m - int(m == 107)
        for j in range(1, U + 1):
            ceiling[j] = max(ceiling[j], min(capm, cp[j][m - 1]))
            bins[ceiling[j]] += 1 << (K - t - j)
        ceiling[U + 1] = max(ceiling[U + 1], capm)
        bins[ceiling[U + 1]] += 1 << (K - t - U)
    assert sum(bins.values()) == 1 << K
    out = Counter()
    for x, y in sorted(bins.items(), reverse=True):
        if not lim:
            break
        out[-(-x // (4 * 10**8))] += min(y, lim)
        lim -= min(y, lim)
    return out


@cache
def actual(side, b, c):
    rows, counts = merge(side, b, c, 2, True)
    return run(rows, 11500, counts=counts)


def calc(side, b, c, g, rs):
    M, S = table(side, rs, b, c, g)
    data = actual(side, b, c)
    factor = c << (K - b)
    z = {}
    for n, m in bands:
        t = trim(S, data, b, m, M[n], g)
        z[n] = [
            powceil(
                ceil(
                    sum(y * coeff(x, (s * g + 7) // 8) for x, y in t.items())
                    * factor
                    / 2**K
                ),
                8,
                g,
            )
            / D(2**K)
            for s in slopes
        ]
    return z


def both(b, g):
    cases = (
        {23: (10, (1, 2, 4, 6, 8, 12)), 29: (5, (1, 2, 4, 10))}
        if b
        else {29: (1, (1,))}
    )
    out = [calc(side, b, c, g, r) for side, (c, r) in cases.items()]
    print(b, g, "slopes", *slopes, flush=True)
    z = {}
    for n, m in bands:
        z[n] = [bits(sum(x)) for x in zip(*(t[n] for t in out))]
        print(b, g, n, m, *z[n], flush=True)
    with open(f"nanchored-{b}-{g}.json", "w") as f:
        json.dump(z, f)


if __name__ == "__main__":
    for b in map(int, sys.argv[1:]):
        for g in (5, 6, 7):
            both(b, g)
