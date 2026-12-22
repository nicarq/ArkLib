from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import ceil, comb, factorial, prod
from pathlib import Path

from observations import (
    TAU,
    code,
    grid,
    grid_conditional,
    mass,
    parts,
    pure,
    reference,
    rr,
    t,
    upper,
    valuations,
)


def exp_up(x):
    assert 0 <= x < 1000
    z = upper(1 / (1 - x / 2**48))
    for _ in range(48):
        z = upper(z * z)
    return z


@cache
def fourth(r):
    if r == 128:
        return F(1)
    z = F(45, 100)
    Z = 1 + 3 * z * z + z**4 / 2
    mass = sum(x * ((Z - 1) / Z) ** i for i, x in enumerate(code(128, r)))
    return F(ceil(mass * Z**127 / (z**31 * 2**98) ** 4 * 2**250), 2**250)


@cache
def shape(d):
    if d == 0:
        return F(1)

    def val(nu):
        t = F(85 * 7 * d, 4 * nu)
        return upper(
            exp_up(31 * nu * F(355, 113 * 128) ** 2)
            * ((1 + t / 2) ** 4 / ((1 + 2 * t / 3) ** 2 * (1 + t / 3))) ** 32
        )

    return min(val(100 * i) for i in range(1, 27))


@cache
def odd_count(v, n):
    assert v == 1 and n == 4
    points = sorted(
        [(t.root(fourth(r), 2, 2**160), f) for r, f in valuations(2, n)], reverse=True
    )
    left = F(1)
    out = 0
    for z, c in points:
        add = min(c, left)
        out += z * add
        left -= add
    return upper(out)


@cache
def harmon(h, a):
    if not h:
        return {0: F(1)}
    prev = harmon(h - 1, a)
    z = Counter()
    for j, b in enumerate(a, 1):
        for u, v in prev.items():
            z[u + j] += v * b / 2
            z[u - j] += v * b / 2
    return z


@cache
def classify(s, K, a):
    vals = Counter()
    for part in parts(s, s):
        den = prod(factorial(j) for j in part) * prod(
            factorial(part.count(j)) for j in set(part)
        )
        w = F(factorial(s), den) * prod(32 + 96 * 2**j for j in part)
        for line in product(
            *[
                [
                    (m, abs(d) * (2 if m else 1))
                    for m, d in harmon(j, a).items()
                    if 0 <= m < K
                ]
                for j in part
            ]
        ):
            d = sum(m**2 for m, k in line)
            vals[d] += w * prod(k for m, k in line) * 2**s
    return tuple(sorted(vals.items()))


@cache
def large(h, K, a):
    return (32 * 2**h + 96 * 4**h) * sum(
        abs(u) for m, u in harmon(h, a).items() if abs(m) >= K
    )


@cache
def counts():
    data = {
        k: t.root(F(int(x, 16), 2**516), 2, 2**160)
        for k, x in (
            row.split() for row in Path("returns.log").read_text().splitlines()
        )
    }
    assert (
        0
        < data["integer"]
        <= data["mod4"]
        <= data["quartet"]
        <= data["packed"]
        <= data["pair"]
    )
    return data


@cache
def scalar(v, k):
    q = counts()
    if v == 0:
        return q["integer" if k % 2 else "mod4"]
    if k % 2:
        return q["mod4"]
    if k == 2:
        return q["quartet"] + F(1, 72) * (q["pair"] - q["quartet"])
    return odd_count(1, k)


@cache
def small0(v, k):
    return upper(
        TAU
        * sum(
            2**k * scalar(j, n) * x
            for j, row in enumerate(mass(v, k)[:2])
            for n, x in enumerate(row)
            if n and x
        )
    )


@cache
def Xstars(v):
    return tuple(t * 2**j for j, t in enumerate(reference(v)))


@cache
def lowdiff(v, p):
    x = Xstars("lead")
    z = Xstars(v)
    a = grid(6, p, "A") if v == "main" else F(0)
    m = Xstars("A")[2] if a else 0

    def deviation(j):
        return grid(j, p, "parity") * 320

    d2 = min(4 * grid(4, p, "e2"), 4 * rr(grid(2, p, "e2") * grid(4, p, "e2") ** 2, 3))
    d3 = 16 * grid(2, p, "e3")

    def cumulant(z, j):
        return z[j] - (3 if j == 4 else 10) * z[j - 2] * z[2]

    def bound(j):
        y = [sum(grid_conditional(a, r) for a in range(4)) / 4 for r in range(6)]
        ref = cumulant(y, j)
        largest = max(
            abs(cumulant([grid_conditional(a, r) for r in range(6)], j) - ref)
            for a in range(4)
        )
        return largest * (32 * 2**j + 96 * 4**j)

    d4 = 3 * d2 * d2 + bound(4)
    d5 = 10 * (x[2] * d3 + d3 * d2) + bound(5)
    r2 = rr(a**6 + m**3, 3) if a else 0
    r3 = d3 + 3 * a * d2 + a**3 + abs(z[3] - x[3])
    r4 = (
        d4
        + 4 * a * d3
        + 6 * x[2] * r2
        + 6 * a * a * d2
        + a**4
        + abs(z[4] - x[4] - 6 * x[2] * m)
    )
    r5 = (
        d5
        + 5 * a * (6 * x[2] * d2 + d4)
        + 10 * x[3] * r2
        + 10 * a * a * d3
        + 10 * (x[2] + d2) * a**3
        + a**5
        + abs(z[5] - x[5] - 10 * x[3] * m)
    )
    omega = (0, 0, r2, r3, r4, r5)
    A = (0, 1, 0, 3 * x[2], 4 * x[3], 5 * x[4]) if a else (0,) * 6
    D = (0, 0, 1, 0, 6 * x[2], 10 * x[3])
    return (omega, A, D, a, d2, deviation(4))


def mixed_cap(v, k, p):
    z = Xstars(v)
    x = grid(6, p, v)
    o, A, D, a, d, _b = lowdiff(v, p)
    return x**k + z[k] + o[k] + A[k] * a + D[k] * d


@cache
def weighted(a0, p, v, k, s, y):
    o, A, D, a, d, b = lowdiff(v, p)
    add = small0(v, k) / p
    ysum = TAU * counts()["packed"] / p
    x = mixed_cap(v, k, p)
    cap = x
    if k == 1:
        cap = grid(2, p, v) + a
    if k == 2:
        cap = grid(2, p, v) ** 2 + Xstars(v)[2] + d + o[2]
    GA = 896
    GD = 160 * (32 * 4 + 96 * 16)
    costs = []
    for K in (5, 6, 7, 12):
        rw = classify(s, K, a0)
        big = sum(
            comb(s, h) * large(h, K, a0) * (y + 4 * sum(map(abs, a0))) ** (s - h)
            for h in range(3, s + 1)
        )
        linear = big + sum(w * min(ysum * shape(e), 1) for e, w in rw)
        general = sum(w * min(add * shape(e), cap) for e, w in rw) + x * big
        terms = (
            o[k] * y**s
            + A[k] * min(a * y**s, GA * linear)
            + D[k] * min(d * y**s, b * y**s + GD * linear)
        )
        costs.append(general + terms)
    return min(costs)


@cache
def charged(a, p, y6, v):
    y = rr(y6)
    error = [0]
    for j in range(1, 7):
        cross = sum(comb(j, k) * weighted(a, p, v, k, j - k, y) for k in range(1, j))
        error.append(rr(TAU / p, 2) * pure(v, j) + cross)
    return tuple(error)
