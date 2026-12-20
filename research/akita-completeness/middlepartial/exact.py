from bisect import bisect_right
from fractions import Fraction as F
from functools import cache
from itertools import pairwise
from math import ceil, comb

import check as c
from harmonic_tail import U, coefficients, data
from low_projection import errors

import high

if not __debug__:
    raise RuntimeError("Use Python assertions.")

V = c.V
N = 157353
X2 = 2 * c.M2
X3 = 8241600
X4 = 2 * c.M4 + 6 * c.M2**2
FULL = (25, 8, 28, 110)
SPARSE = (22, 8, 15, 56)
LEVELS = (F(4, 5), F(9, 10), F(19, 20), F(1))
ORDERS = (1, 2, 3, 4, 5, 6, 8)
SCALE = 10**6


@cache
def jumps(i):
    prev = F()
    out = []
    for k, (a, b) in enumerate(high.wall(i, 66000)):
        if a * prev.denominator > b * prev.numerator:
            prev = F(a, b)
            out.append((k, 25000 * prev.numerator, 37 * prev.denominator))
    assert out[0][0] == (3322, 3650, 3174, 3173)[i]
    return out


@cache
def rates(i, d):
    assert -500 <= d <= 500
    vals = []
    for h in c.KNOTS:
        k0 = jumps(i)[0][0] - d - 1 - h
        assert k0 > 0 and k0**2 > V
        val = min(((k - d - 1 - h) ** 2 - V) ** 2 * b // a for k, a, b in jumps(i))
        assert val > 0
        vals.append(F(1, val))
    slopes = [
        (b - a) / (v - u) for (a, b), (u, v) in zip(pairwise(vals), pairwise(c.KNOTS))
    ]
    assert slopes == sorted(slopes) and min(slopes) > 0
    return vals


@cache
def tariff(i, d, h):
    assert c.LO <= h <= c.HI
    k = bisect_right(c.KNOTS, h) - 1
    if k == len(c.KNOTS) - 1:
        return rates(i, d)[-1]
    x, y = c.KNOTS[k : k + 2]
    a, b = rates(i, d)[k : k + 2]
    return ((y - h) * a + (h - x) * b) / (y - x)


@cache
def powers(z):
    return tuple(high.root(F(201, 200) * z * z, p, 10**8) for p in ORDERS)


@cache
def menu(blocks, h, cut, t):
    out = []
    for p in ORDERS:
        rows = coefficients(blocks, h, p, abs(cut), cut > 0)
        out.append((rows[0][t], sum(row[t] for row in rows[1:])))
    return tuple(out)


@cache
def y(blocks, h, cut, t, z):
    b = min(u + v * x for (u, v), x in zip(menu(blocks, h, cut, t), powers(z)))
    return high.root(b, t, SCALE) if b else F(0)


@cache
def errs(q, t):
    return tuple(high.up(x, 10**18) for x in errors(q, t))


@cache
def err(t, q, z, a):
    coeff = (1, a + 12, (2 * a + 12) ** 2, (5 * a + 65) ** 3)
    return high.up(
        z * sum(comb(t, u) * w * coeff[u] for u, w in enumerate(errs(q, t))), SCALE
    )


@cache
def poly(spec, z, a, opening):
    blocks, h, cut, q = spec
    n = N if opening else 0
    mean = y(blocks, h, cut, 1, z)
    second = (y(blocks, h, cut, 2, z) + high.root(a * a + 121, 2, SCALE)) ** 2
    fourth = (y(blocks, h, cut, 4, z) + F(1774, 1000) * a + 11) ** 4
    t = F(5, 10**6) if opening else 0
    raw = X4 + 6 * X2 * second + 4 * X3 * mean + fourth + err(4, q, z, a)
    base = (
        (1 + t) * raw + V**2 + (6 * n - 2 * V) * (X2 + second) + 3 * n * n - 2 * V * n
    )
    base += (6 * n + 2 * V) * err(2, q, z, a)
    if opening:
        base += 10**6 + (8 * n * 397 + F(4 * V, 1000)) * (mean + err(1, q, z, a))
    assert base > 0
    return ceil(base)


@cache
def grid(profile):
    return tuple(c.lists(profile))


@cache
def cost(profile, spec, i, d, floor):
    lines = []
    for p, q, a, h, z in grid(profile):
        w = tariff(i, d, max(h, floor))
        lines.append((q - p, high.up(w * poly(spec, z, a, i < 2), 10**10)))
    return tuple(lines)


def fees(profile, spec, d=0, floor=c.LO):
    bands = [cost(profile, spec, i, d, floor) for i in range(4)]
    tail = c.S * (c.PREFIX * 218 * F(1, 2**289) + F(1, 2**220) + 512 * 10 * c.GRID[-1])
    return tuple(
        ceil(
            c.N
            * c.FACTOR
            * (
                tail
                + c.BETA
                * sum(
                    c.CAPS[i] * high.N[i] * sum(w * max(0, x - b) for w, x in band)
                    for i, band in enumerate(bands)
                )
            )
        )
        for b in LEVELS
    )


def setup():
    high.schedule()
    assert 2 * int(c.low.reference()[3]) == X3
    assert 6 * X2 > 2 * V and 4 * X3 > 4 * V / F(1000)
    assert c.PREFIX * F(2**32, high.Q) ** (128 * 2 * 14) < F(201, 200)
    assert 28672 + 19040 + 9520 + 448 * 17 < 65000
    assert 9632 + 4816 + 448 * 17 <= 22100
    for cut in (1, 2):
        r, b = data(cut)
        assert b < 17 and 896 * sum(row[1] for row in r) <= 33000 * U
        print(
            "scope",
            cut,
            "bound",
            float(b),
            "mass",
            sum(row[1] for row in r) / U,
            "variance",
            2 * r[0][2] / U,
            flush=True,
        )
    for q in (1, 2):
        for t in (1, 2, 4):
            print("low error", q, t, *map(float, errs(q, t)), flush=True)
    for i in range(4):
        print("jumps", i, len(jumps(i)), jumps(i)[0][0], flush=True)
    print("credit", *LEVELS, flush=True)


CASES = (
    (5, 1, 1, 2),
    (5, 1, 1, 1),
    (6, 1, 1, 2),
    (8, 2, 1, 2),
    (4, 1, 2, 2),
    (5, 1, 2, 2),
    (5, 1, -2, 2),
    (6, 1, -1, 2),
    (8, 2, -1, 2),
    (6, 1, -2, 1),
    (8, 2, -2, 1),
)


def main():
    setup()
    for spec in CASES:
        for profile in (
            (FULL, SPARSE) if spec in ((5, 1, 1, 2), (5, 1, -2, 2)) else (FULL,)
        ):
            for d in (
                (0, 50, 100, 150) if spec in ((5, 1, 1, 2), (5, 1, 2, 2)) else (0,)
            ):
                print("fees", profile, spec, d, *fees(profile, spec, d), flush=True)


if __name__ == "__main__":
    main()
