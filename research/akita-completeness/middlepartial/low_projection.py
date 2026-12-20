from fractions import Fraction as F
from functools import cache
from math import comb, factorial

import check as c
from binary_low import binary_mass, code, collision, opposite, packed_rank


@cache
def repeated(v, k, q):
    if q == 1:
        return c.loss(v, k)
    if v < 2:
        return c.radical(F(1, 2 ** ((129 if not v else 98) * q)))
    bounds = []
    for order in range(128):
        count = code(128, order)[k] - code(128, order + 1)[k]
        if not count:
            continue
        t = F(count * factorial(k), 96**k)
        rank = 128 - order
        mass = collision(rank) if v == 2 else binary_mass(packed_rank(rank))
        if v == 3 and k == 2 and order == 64:
            mass = min(mass, opposite())
        bounds.append((c.radical(mass**q), t))
    remain = F(1)
    total = F()
    for x, t in sorted(bounds, reverse=True):
        a = min(remain, t)
        total += a * x
        remain -= a
        if not remain:
            break
    return total


@cache
def unit(k, q):
    return sum(
        x * repeated(v, j, q)
        for v, row in enumerate(c.low.absolute(k))
        for j, x in enumerate(row)
        if j and x
    )


@cache
def pair(k, q):
    m = c.low.reference()

    def rest(t):
        return sum(sum(row) for row in c.low.absolute(t))

    return sum(
        comb(k, r)
        * (
            unit(r, q) * abs(m[k - r])
            + unit(k - r, q) * abs(m[r])
            + min(unit(r, q) * rest(k - r), unit(k - r, q) * rest(r))
        )
        for r in range(k + 1)
    )


@cache
def errors(q, t):
    size = 128 * q

    def dim(u):
        return sum(
            comb(size, i) * sum(comb(size - i, j) for j in range((2 * u - i) // 2 + 1))
            for i in range(2 * u + 1)
        )

    return tuple(
        c.radical(F(201, 200) * dim(u))
        * sum(
            comb(t - u, r) * pair(r, q) * 33000 ** (t - u - r)
            for r in range(1, t - u + 1)
        )
        for u in range(t)
    )
