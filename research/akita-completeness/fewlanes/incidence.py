from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import ceil

from mask_law import DENSITY, MISS

P = 11
SCALE = 10**12


def shift(vec, t):
    return tuple(vec[(j - t) % 8] * (1 if 0 <= j - t < 8 else -1) for j in range(8))


@cache
def maps(kind):
    n = 8 if kind == "both" else 4
    cols = []
    for i in range(n):
        raw = [int(i == j) for j in range(n)]
        if kind == "both":
            x = raw
        elif kind == "twin":
            x = [z for y in raw for z in (y, y)]
        else:
            parity = int(kind == "odd")
            x = [raw[j // 2] if j % 2 == parity else 0 for j in range(8)]
        a, b, c, d, e, f, g, h = x
        vec = (a, b + h, c + g, d + f, e, f - d, g - c, h - b)

        mats = [vec] + [
            tuple(x + y for x, y in zip(shift(vec, t), shift(vec, -t), strict=True))
            for t in (1, 2, 3)
        ]
        cols.append(mats)
    return tuple(
        tuple(tuple(col[t][j] for col in cols) for t in range(4)) for j in range(8)
    )


def rank(a, p=P):
    b = [list(x) for x in a]
    k = 0
    for i in range(len(b[0])):
        r = next((j for j in range(k, len(b)) if b[j][i] % p), None)
        if r is None:
            continue
        b[r], b[k] = b[k], b[r]
        inv = pow(b[k][i], -1, p)
        for j in range(k + 1, len(b)):
            c = b[j][i] * inv % p
            if c:
                for z in range(i, len(b[j])):
                    b[j][z] -= c * b[k][z]
        k += 1
    return k


def projective(n, p=P):
    for k in range(n):
        for v in product(range(p), repeat=n - k - 1):
            yield (0,) * k + (1,) + v


@cache
def layer_counts(kind, indices):
    counts = Counter()
    matrices = maps(kind)
    n = len(matrices[0][0])
    for v in projective(len(indices)):
        chosen = [(matrices[i], a) for i, a in zip(indices, v) if a]
        mat = [
            [sum(a * m[t][j] for m, a in chosen) for j in range(n)] for t in range(4)
        ]
        counts[rank(mat)] += 1
    assert sum(counts.values()) == (P ** len(indices) - 1) // (P - 1)
    return counts


@cache
def cost(kind, free, indices, others):
    result = F()
    for n, count in layer_counts(kind, indices).items():
        if free:
            result += count * F(8**others, 64**n)
        else:
            result += count * F(8 ** min(n, others) * 4 ** max(0, others - n), 32**n)
    return min(SCALE, ceil(SCALE * result))


def partitions(n):
    if n == 1:
        yield (0,)
        return
    for v in partitions(n - 1):
        for k in range(max(v) + 2):
            yield v + (k,)


@cache
def distinct(powers):
    if not powers:
        return 1
    a = powers[0]
    others = powers[1:]
    total = (4 + 12 * 2**a) * distinct(others)
    for j, x in enumerate(others):
        total -= distinct(tuple(sorted(others[:j] + others[j + 1 :] + (a + x,))))
    return total


@cache
def candidates(kind, groups, js):
    mult = Counter(zip(groups, js))
    if len(mult) == 1:
        return ()
    singles = {i for i, m in mult.items() if m == 1}
    active = singles or set(mult)
    divided = kind in ("even", "odd")
    twin = kind == "twin" and all(j % 2 == 0 for j in js)
    cells = {}
    for k, j in mult:
        label = j % 2 if divided else j % 4 if twin else 0
        cells.setdefault((k, label), []).append(j)
    options = []
    for (k, label), indices in cells.items():
        if not any((k, j) in active for j in indices):
            continue
        count = sum(len(l) for (_, u), l in cells.items() if u == label) - len(indices)
        options.append((tuple(sorted(indices)), count))
    assert options
    return tuple(options)


@cache
def estimate(kind, free, r, limit):
    total = diag = count = 0
    for k in partitions(r):
        weight = distinct(tuple(sorted(Counter(k).values())))
        dimension = (8 if kind == "both" else 4) * len(set(k))
        density = DENSITY**dimension
        sum_all = sum_equal = 0
        for js in product(range(8), repeat=r):
            options = candidates(kind, k, js)
            x = min(
                (cost(kind, free, ids, min(c, limit)) for ids, c in options), default=0
            )
            sum_all += x
            count += weight
            if r == 4 and k[0] == k[1] and js[0] == js[1]:
                sum_equal += x
        total += density * weight * sum_all
        diag += density * weight * sum_equal
    assert count == 224**r
    return total / (SCALE * count) + MISS, diag / (SCALE * count) + MISS


@cache
def bounds(kind, free):
    b, c, d = [estimate(kind, free, r, r - 1)[0] for r in (2, 3, 4)]
    f = estimate(kind, free, 3, 1)[0]
    g, e = estimate(kind, free, 4, 2)
    return b, c, d, f, g, e


def errors(kind, free):
    b, c, d, f, g, e = bounds(kind, free)
    return (
        0,
        0,
        381 * b + F(1, 1000),
        5220 * c + 8780 * f + F(1, 50),
        72000 * d + 73000 * g + 188000 * (b + e) + 1,
    )


def report():
    for kind in ("even", "odd", "twin", "both"):
        for free in (False, True):
            print(
                kind,
                free,
                "incidences in billionths",
                *(ceil(10**9 * x) for x in bounds(kind, free)),
                flush=True,
            )
            print(
                kind,
                free,
                "costs in thousandths",
                *(ceil(1000 * x) for x in errors(kind, free)),
                flush=True,
            )
        candidates.cache_clear()


if __name__ == "__main__":
    report()
