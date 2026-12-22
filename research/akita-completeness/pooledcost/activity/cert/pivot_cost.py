from fractions import Fraction as F
from functools import cache
from math import comb

from observations import SHELLS, lane_density, ratio, t, uniform, upper
from tilt import estimate


@cache
def row_cost(N, q):
    def point(a, v):
        return comb(2 * a, a) * comb(N - 2 * a - v, q - a - v) * 2 ** (q - a)

    return tuple(
        tuple(
            max(point(a, v) for a in range((j + 1) // 2, q - v + 1))
            for v in range(q - (j + 1) // 2 + 1)
        )
        for j in range(2 * q + 1)
    )


@cache
def mod4(N, q, s):
    p = row_cost(N, q)
    return min(
        F(1),
        F(
            sum(
                comb(s, j) * 2**j * sum(comb(s - j, v) * x for v, x in enumerate(t))
                for j, t in enumerate(p)
                if j <= s
            ),
            (2**q * comb(N, q)) ** 2,
        ),
    )


@cache
def supported(q, r):
    return upper(
        sum(
            w
            * (
                min(1, comb(16, r) * mod4(n - k0 + q, q, 8 * r))
                if k0 >= q and n - k0 >= q
                else 1
            )
            for n, k0, w in SHELLS
        )
    )


@cache
def power_h(h, k, lanes=1):
    rate = {2: 804, 4: 536, 6: 456, 8: 418, 10: 397, 12: 383, 14: 374}
    density = lane_density(lanes) if k == 16 else {2: 1, 4: 1, 8: 2**16}[k]

    def use(j):
        value = uniform(j, k)
        if j in rate:
            value = min(value, estimate(j, k, rate[j])[0])
        return min(1, 64 * density * value)

    return min(t.root(F(use(j)) ** h, j, 2**320) for j in range(h, max(17, h + 1)))


@cache
def limit(h, r):
    return max([power_h(h, k) for k in (2, 4, 8)] + [power_h(h, 16, r)])


@cache
def discount(h, q, f):
    product = ratio(q, f)
    total = F(0)
    for r in range(1, 16):
        v = min(F(1), product * limit(h, r))
        v2 = min(F(1), product * limit(h, r + 1))
        assert v >= v2
        if v != v2:
            total += supported(q, r) * (v - v2)
    return upper(total + min(F(1), product * limit(h, 16)))


@cache
def isolated_error(h):
    down = power_h(h, 16, 16)
    out = max(down, *[power_h(h, k) for k in (2, 4, 8)])
    for r in range(1, 16):
        if limit(h, r) == limit(h, r + 1):
            continue
        c = F(
            comb(16, r) * sum(comb(8 * r, j) * 2**j for j in range(min(31, 8 * r) + 1)),
            2**129,
        )
        out += min(1, c) * (limit(h, r) - limit(h, r + 1))
    return out
