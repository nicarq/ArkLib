from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import comb, factorial, isqrt, log2

import bandclasses as b
import coupled as t
from dyadic import blocks

assert __debug__
M = (0, 4, 6, 8, 10, 12)
C = (1, 2, 3, 4, 6)


def regions():
    d = b.regions()
    for i in range(120, 140):
        if i % 10 < 4:
            d[(30 + i) % 64].append(i)
    assert sum(len(x) for x in d.values()) == 126
    for z, v in d.items():
        assert len({i % 10 for i in v}) == len(v) <= 3
        assert all((3312 + 8 * i) % 512 == 8 * z for i in v)
        if any(i < 140 and i % 10 < 4 for i in v):
            assert z >= 10
            assert all(i % 10 >= 4 for i in v if i >= 160)
            assert sum(i < 140 for i in v) == 1
            assert sum(i >= 230 for i in v) == len(v) - 2
    return d


def conjugate(m):
    return Q(m, m - 4) if m != 4 and m else Q(0) if m == 4 else Q(1)


def root(x, n):
    if not x:
        return 0
    shift = max(0, x.bit_length() // n - 96)
    a = t.up(x, 1 << (shift * n))
    v = 1 << t.up(a.bit_length(), n)
    while True:
        w = ((n - 1) * v + a // v ** (n - 1)) // n
        if w >= v:
            break
        v = w
    v += int(v**n < a)
    assert v**n >= a
    return v << shift


@cache
def side(k, i, w, c):
    g = t.t.grid(w, k)
    if c == 1:
        return g[i] if i % 2 == 0 else isqrt(g[i - 1] * g[i + 1]) + 1
    lo = 2 * (i * c // (2 * (c - 1)))
    b = i * c - lo * (c - 1)
    a = 2 * (c - 1) - b
    if not b:
        return root(g[lo] ** a, 2 * c)
    return root(g[lo] ** a * g[lo + 2] ** b, 2 * c)


@cache
def density(q, c, p):
    d = 2 * q
    amp = Q(t.plane(c * d), t.SCALE)
    return t.root(amp, d.numerator * p, d.denominator)


@cache
def terms(k, p, m):
    q = conjugate(m)
    base = t.adjusted(k)
    if m != 4:
        d = 2 * q
        a = d.numerator
        b = d.denominator
        pk = density(q, 1, p)
        coeff = {c: density(q, c if c != 1 else 0, p) for c in C}
        assert max(t.cost(4, w) for w in blocks) <= 768
        costs = [t.SCALE >> t.cost(4, w) for w in blocks]
    out = []
    for i, values in base.items():
        if m == 4:
            out.append([t.up(y * t.plane(Q(0)) ** p, t.SCALE**p) for y in values])
            continue
        avail = [c for c in C if c == 1 or i * c <= 192 * (c - 1)]
        right = [min(coeff[c] * side(k, i, w, c) for c in avail) for w in blocks]
        result = []
        for left, v in zip(values, blocks, strict=True):
            first = t.up(pk * t.t.grid(v, 2 * k)[i], 1 << i)
            other = t.up(
                sum(
                    min(2 * first, y) * price
                    for y, price in zip(right, costs, strict=True)
                ),
                t.SCALE,
            )
            result.append(root(left ** (a - b) * min(first, other) ** b, a))
        out.append(result)
    return out


@cache
def adjusted(k, p):
    return [
        [tuple(terms(k, p, m)[i][v] for m in M) for v in range(len(blocks))]
        for i in range(192)
    ]


@cache
def moments(k, o, x, p):
    if not p:
        return t.moments(k, (o, x, 0, 0))
    prior = t.grid((o, x + p), Q(1))
    rows = []
    for v in blocks:
        row = []
        for m in M:
            grid = t.grid((o, x), conjugate(m))
            row.append(t.up(grid * t.late(m, v), t.SCALE) if m else grid)
        rows.append(row)
    return [prior] + [
        t.up(
            1001
            * sum(
                min(x * y for x, y in zip(rr, aa, strict=True))
                for rr, aa in zip(rows, layer, strict=True)
            ),
            1000 * t.SCALE,
        )
        for layer in adjusted(k, p)
    ]


@cache
def estimate(k, o, x, p):
    if not p:
        return t.estimate(k, (o, x, 0, 0))
    mom = moments(k, o, x, p)
    grade, start = ((0, 0), (84, 7072), (98, 11168), (68, 11008), (58, 12544))[k]
    return Q(
        t.rounded(t.taylor(mom, grade, start) + t.upper_layers(mom, start, t.CAP[k])),
        t.PRICE,
    )


def totals(price=estimate, tangent=None):
    d = regions()
    prices = [t.price(n) for n in t.TYPES]
    vals = [Q(0)] * 5
    for cols in b.groups(d):
        den = sum(t.U[j < 80] for j in cols)
        weights = tuple(sorted({(9 + int(j < 80), t.U[j < 80] / den) for j in cols}))
        f = b.lower(weights)
        if tangent is not None:
            f *= tangent * Q(4992, 10) / den
        assert f > 0
        used = {j for idx in cols for j in d[idx // 8]}
        if any(i < 140 and i % 10 < 4 for i in used):
            assert max(Counter(i % 10 for i in used if 160 <= i < 230).values()) <= 1
        poly = Counter({(0, 0, 0, 0, (), 0): Q(1)})
        for j in cols:
            chosen = d[j // 8]
            o = sum(i < 160 and i % 10 >= 4 for i in chosen)
            r = sum(i >= 160 for i in chosen)
            p = len(chosen) - o - r
            early = next(
                (1 << (i % 10) for i in chosen if 160 <= i < 230 and i % 10 >= 4), 0
            )
            late = next((1 << (i % 10) for i in chosen if i >= 230), 0)
            w = t.U[j < 80] * prices[j < 80] / den
            for (k, x, y, z, u, v), a in list(poly.items()):
                if k < 4:
                    poly[k + 1, x + o, y + r, z + p, u + (early,), v | late] += a * w
        for (k, x, y, z, u, v), a in poly.items():
            free = sum(1 for h in u if h and not h & v) if z else 0

            cost = price(k, x + free, y - free, z) if k else Q(1)
            vals[k] += (
                comb(4, k)
                * factorial(k)
                * a
                * t.FLOOR ** ((4 - k) * t.POWER)
                * cost
                / f
            )
    print([round(log2(x), 3) for x in vals], flush=True)
    return vals


def check():
    b.cap()
    vals = totals()
    loss = (
        t.caps()
        + Q(512, 2**157)
        + Q(49, 100000 * 2**136)
        + Q(1, 2**168)
        + Q(1, 2**1490)
        + Q(1, 2**147)
    )
    for h, limit in (
        ((0, t.H, t.H, t.H, t.H), Q(41, 1000)),
        ((0, 2400, 1600, 1400, 1150), Q(53, 100)),
    ):
        units = (loss + t.joint_cost(vals, h)) * 2**136
        print(h, float(units), flush=True)
        assert units < limit
    assert (loss + 20 * sum(vals)) * 2**136 < Q(59, 100)


if __name__ == "__main__":
    check()
