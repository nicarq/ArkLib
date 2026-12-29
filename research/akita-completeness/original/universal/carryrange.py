from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import pairwise
from math import comb, log2

import rankcarry as rc

assert __debug__
Q = rc.Q


def lengths(j, upper):
    h = Q // 2
    L = 8**j
    if upper:
        t = 8 ** (11 - j)
        a, b = divmod(Q, t)
        return [(a, t - b), (a + 1, b)]
    lo = (4 * (L - 1) // 7 - h) % L
    hi = (4 * (L - 1) // 7 + h) % L
    return [(L - lo, 1), (hi + 1, 1), (L, (Q - (L - lo) - (hi + 1)) // L)]


@cache
def common(j, upper):
    groups = lengths(j, upper)
    assert sum(a * b for a, b in groups) == Q
    M = 8 ** (j - 1)
    breaks = sorted({1, M} | {z for n, _ in groups for z in (n % M + 1, M - n % M)})
    gaps = []
    for x, y in pairwise(breaks):
        w = 0
        for n, c in groups:
            a, b = divmod(n, M)
            w += F(n * c, Q) * F(M * M * a * (a - 1 + (x <= b) + (M - x <= b)), n * n)
        gaps.append((w, F(y - x, M)))
    G = max(w for w, _ in gaps if sum(v for z, v in gaps if z < w) < F(1, 100000))
    return G, sum(max(0, G - w) * v for w, v in gaps)


@cache
def mass(i):
    return sum(comb(i, j) * (-F(21, 128)) ** j * comb(2 * j, j) for j in range(i + 1))


def shared(n, k):
    def poly(g, e):
        return sum(
            comb(n, i) * g**i * (1 - g + e) ** (n - i) * mass(i) ** k
            for i in range(n + 1)
        )

    return max(
        poly(*common(j, upper)) for j in range(k + 1, 11) for upper in (False, True)
    )


@cache
def highcases(s):
    return rc.highcases(s)


def private(n):
    rc.N = n

    @cache
    def factors(a):
        if a[0][0] == ():
            return (a[0][1] << 40,)
        t = defaultdict(list)
        for x, v in a:
            t[x[0]].append((x[1:], v))
        sub = {x: factors(tuple(v)) for x, v in t.items()}
        out = []
        for values in zip(*sub.values(), strict=True):
            out.extend(
                (
                    sum(values),
                    rc.ceil_root(rc.coll(dict(zip(sub, values, strict=True)))),
                )
            )
        return tuple(out)

    def bounds(s):
        h = [0] * 4
        for a in highcases(s):
            for i, v in enumerate(factors(a)):
                h[i.bit_count()] = max(h[i.bit_count()], v)
        return h

    lo = rc.low()
    h = [0] * (11)
    for j, (w, z) in enumerate(zip(bounds(0), bounds(1), strict=True)):
        p = rc.repeat({-1: z, 0: w, 1: z}, n)
        for pivot, H in enumerate((sum(p.values()), max(p.values()))):
            for m in range(8):
                r = m + j + pivot
                if 1 <= r <= 10:
                    v = F(
                        H * lo**m << (n * max(0, 23 - 9 * m)),
                        Q ** (3 * n) << (n * max(0, 9 * m - 23)),
                    )
                    h[r] = max(h[r], v)
    factors.cache_clear()
    return h[1:]


def certified(v, k):
    b = int(-100 * log2(v) / k)
    assert 0 < v <= 1 and (v.numerator**100 << (b * k)) <= v.denominator**100
    return b


def rankcost(p, s, n, d, arbitrary):
    groups = 8 * n if arbitrary else min(8 * n, 336 - 6 * (44 - n))
    a = 4096 - d - 24 * 64
    full = max(
        b * a - 256 * max(b * k - v for k, v in enumerate(p)) for b in range(s, 360)
    )
    return (full * n + s * 64 * (24 * n - groups)) // (100 * n)


if __name__ == "__main__":
    for n in range(6, 45, 2):
        p = [0] + [certified(v, 1) for v in private(n)]
        r = min(v // k for k, v in enumerate(p) if k)
        s = min(certified(shared(n, k), k) for k in range(1, 10))
        assert r >= s
        if n == 6:
            assert rankcost(p, s, n, 1536, True) >= 3074
        if n == 36:
            assert rankcost(p, s, n, 1968, True) == 4745
        if n == 38:
            assert rankcost(p, s, n, 1968, True) >= 4808
        print(
            n,
            r,
            s,
            rankcost(p, s, n, 1968, True),
            rankcost(p, s, n, 1968, False),
            rankcost(p, s, n, 1536, True),
            p,
            flush=True,
        )
