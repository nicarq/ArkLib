from functools import cache
from math import ceil, comb
from pathlib import Path

import bias
import differences5 as diff
from cert5 import fallbackrate, rate, small
from law import F, Q, p, sqrt_up
from listprice import BASE, B, integrate, law_grid
from powers5 import fit, shiftpoly
from rare5 import tailfn
from tail3 import Q as scale
from tail3 import bigexp

from terminal import explow

assert __debug__


def squares(m, v, x, shift, noise):
    y = fit(v, m // 2)
    top = 0
    for j in range(len(y)):
        z = [comb(i, j) * t for i, t in enumerate(y) if i >= j]
        top += sqrt_up(bias.dots(bias.mul(z, z), v)) * shift**j
    cost = top**2 + bias.dots([abs(t) for t in bias.mul(y, y)], noise)
    cost = F(ceil(cost * 10**32), 10**32)

    def squared(t):
        return sum(a * t**k for k, a in enumerate(y)) ** 2

    assert min(shiftpoly(y, x)) > 0
    return cost, squared


def main_model(high, m):
    nu, v = law_grid(high, m)
    f = diff.hits(high)
    A = 4090 if high else 13000
    noise = [F(896 * A, 28000) ** k * (diff.BOUND + f[k] / Q) for k in range(m + 1)]

    def scaled(x):
        return F(x - 896 * (nu + 4), 28000)

    start = 1900000 if high else 1780000
    cost, square = squares(m, v, scaled(start), F(7 * 896, 100 * 28000), noise)
    return lambda x: cost / square(scaled(x)) if x >= start else 1


@cache
def hist(high):
    raw = [
        tuple(map(int, line.split()))
        for line in Path("listbins.hist").read_text().splitlines()
    ]
    if high:
        raw = [(i, z, x) for i, x, z in raw]
    assert sum(x for i, x, _ in raw) == p
    mu = round(F(sum(x * i for i, x, _ in raw), p))
    return F(mu, 16), [
        F(sum(x * (i - mu) ** j for i, x, _ in raw), p * 16**j) for j in range(35)
    ]


def grouped(n, m, high=False):
    nu, terms = hist(high)
    assert m < len(terms)
    v = [t / n**j for j, t in enumerate(bias.power(terms[: m + 1], n))]
    y = fit(v, m // 2)
    x = 0
    while min(shiftpoly(y, x)) <= 0:
        x += 1
    noise = [F(8 * (4090 if high else 13000) ** k, Q) for k in range(m + 1)]
    cost, square = squares(m, v, F(x), F(7, 100), noise)
    base = square(x)

    def fn(t):
        z = F(t - 896 * F(5124, 8), 784) - nu - 4
        return min(1, cost / (square(z) - base)) if z > x else 1

    return fn


def pairrates():
    a, b = tailfn(4), tailfn(8)
    edges = [F(k, 16) for k in (1, 4, 8, 12, 14, 15, 16)]

    def few(x):
        t = F(16 * x - 896 * 5124, 15)
        return b(t) if t > 896 * BASE else 1

    def many(x):
        t = [x - 112 * (5124 - BASE) * k for k in edges[1:]]
        return max((a(z) if z > 896 * BASE else 1) / k for k, z in zip(edges, t))

    return lambda x: (a(x) + 128 * few(x) + 2 * many(x)) / Q


def main():
    diff.spectral()
    primary = [main_model(False, 24), main_model(True, 34)]
    reg = lambda x: min(fn(x) for fn in primary)
    first = [grouped(56, m) for m in [8, 10, 12, 14, 16, 18, 20]] + [
        grouped(56, m, True) for m in [22, 24, 26, 28]
    ]
    second = [grouped(28, m) for m in [12, 14, 16, 18]]
    eight = tailfn(8)
    tails = [
        reg,
        lambda x: diff.excluded() * min(f(x) for f in first) / Q,
        lambda x: 4 * 16 * 2**16 * min(f(x) for f in second) / Q,
        lambda x: 8 * 8 * 2**8 * eight(x) / Q,
        pairrates(),
    ]
    total = integrate(tails, rate)
    face = integrate([lambda x: min(f(x) for f in second) / Q], fallbackrate)
    costs = [small(), diff.projections() / B] + total + face
    print("in units of 40.96 exp(-96)", [float(k * bigexp(96) / scale) for k in costs])
    print("total", float(sum(costs) * bigexp(96) / scale))
    assert sum(costs) * bigexp(96) < F(27, 10) * scale
    assert F(27, 10) * B * scale * 2**134 < 5 * explow(F(96))


if __name__ == "__main__":
    main()
