from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import log2

Q = 2**32 - 99
N = 44
assert __debug__


def repeat(a, n):
    b = {0: 1}
    for _ in range(n):
        c = defaultdict(int)
        for i, u in b.items():
            for j, v in a.items():
                c[i + j] += u * v
        b = c
    return b


def coll(a):
    return sum(x * x for x in repeat(a, N // 2).values())


def low():
    p = repeat({j: 1 for j in range(-4, 4)}, 4)
    return max(
        coll({i + 2: v for i, v in p.items() if (i + 2) % 8 == r}) for r in range(8)
    )


@cache
def pairs(a, b):
    d = defaultdict(Counter)
    for x in range(a - 1024, a + 1024):
        for y in range(b - 1024, b + 1024):
            u = (x + 4) // 8 + (y + 4) // 8
            v = ((x + 4) // 8 + 4) // 8 + ((y + 4) // 8 + 4) // 8
            d[x + y][
                u,
                v,
                (((x + 4) // 8 + 4) // 8 + 4) // 8 + (((y + 4) // 8 + 4) // 8 + 4) // 8,
            ] += 1
    return d


def high(s, k, a, b, c, d):
    p, q = pairs(a, b), pairs(c, d)
    h = Counter()
    for i, x in p.items():
        for (u, v, w), m in x.items():
            for (y, z, t), n in q.get(i - 2048 * s + k, {}).items():
                h[u - y, v - z, w - t] += m * n
    return h


def highcases(s):
    cases = set()
    for k in range(-2, 3):
        for i, j in product(range(3), repeat=2):
            h = high(s, k, int(i > 0), int(i > 1), int(j > 0), int(j > 1))
            cases.add(tuple(sorted((x, v) for x, v in h.items())))
    return cases


def ceil_root(x):
    a, b = 0, 1 << ((x.bit_length() + N - 1) // N)
    while b - a > 1:
        t = (a + b) // 2
        if t**N >= x:
            b = t
        else:
            a = t
    assert (b - 1) ** N < x <= b**N
    return b


def recurse(h, P):
    if not P:
        return h[()] << 40
    t = defaultdict(dict)
    for x, v in h.items():
        t[x[0]][x[1:]] = v
    p = {x: recurse(v, P[1:]) for x, v in t.items()}
    return ceil_root(coll(p)) if P[0] else sum(p.values())


@cache
def maxima(s):
    out = [0] * 4
    for a in highcases(s):
        for P in product(range(2), repeat=3):
            out[sum(P)] = max(out[sum(P)], recurse(dict(a), P))
    return out


def score(m, j, pivot):
    w, z = maxima(0)[j], maxima(1)[j]
    p = repeat({-1: z, 0: w, 1: z}, N)
    H = max(p.values()) if pivot else sum(p.values())
    num = H * low() ** m << (N * max(0, 96 - 73 - 9 * m))
    den = Q ** (3 * N) << (N * max(0, 73 + 9 * m - 96))
    b = int(100 * (log2(den) - log2(num)) // 1)
    assert (num**100 << max(0, b)) <= (den**100 << max(0, -b))
    return b


if __name__ == "__main__":
    for j in range(4):
        print(j, [score(0, j, pivot) for pivot in range(2)])
    for r in range(1, 11):
        v = min(
            (score(m, j, pivot), m, j, pivot)
            for j in range(4)
            for m in range(8)
            for pivot in range(2)
            if m + j + pivot == r
        )
        print(r, v)
        assert v[0] >= 311 * r
