from fractions import Fraction as F
from functools import cache
from math import ceil

from common_report import TIGHT, compare
from estimates import CENTRES, FULL, Request, integrate
from measure import boundpoly, h_block, moment_grid, rawgroup, sizes, sos, upperpoly
from observations import (
    TAU,
    WEIGHT,
    Marginal,
    carried,
    cols,
    dev,
    grid,
    pure,
    rr,
    target,
    types,
)
from phases import totalE
from resources_bound import allowance_at


@cache
def fractions(D):
    assert D in (40, 43, 47)
    extent = 2 if D == 40 else 3 if D == 43 else 4
    labels = [{i for i, _ in cols(c).values()} for c in range(256)]
    masks = []
    for j, x in enumerate(labels):
        medium = {k for k, y in enumerate(labels) if len(x & y) + D - 37 >= 35}
        possible = {k for k, y in enumerate(labels) if len(x & y) + D - 37 >= 37}
        assert possible == {(j + t) % 256 for t in range(-extent, extent + 1)}
        for r in range(64):
            assert sum(bool(x & labels[c]) for c in range(r, 256, 64)) <= 1
        for r in range(32):
            assert sum(bool(x & labels[c]) for c in range(r, 256, 32)) <= 1
        assert all(
            len(labels[a] & labels[b]) + D < 74
            for a in possible
            for b in possible
            if min((a - b) % 256, (b - a) % 256) > extent
        )
        for u in range(-extent, 1):
            w = {(j + u + t) % 256 for t in range(extent + 1)}
            weak = {(3 * c) % 64 for c in w}
            mid = {(3 * c) % 64 for c in medium - w}
            rest = (
                {t for t in range(64) if t // 4 in {y // 4 for y in weak | mid}}
                - weak
                - mid
            )
            masks.append((weak, mid, rest))
    vals = {}
    for o in (False, True):
        v = sizes(16, 1, o)
        assert min(n for n, w in v if w) >= (5 if o else 10)
        vals[o] = tuple(
            max(F(sum(v[j][1] for j in g[i]), sum(w for n, w in v)) for g in masks)
            for i in range(3)
        )
    print("weak, medium, other weights", D, vals, flush=True)
    return vals


@cache
def degraded(n, e, o, a, p):
    g = 5 if o else 10
    strong = h_block(n, e, 16 if o else 35, -63, a, p)
    quad = h_block(n, e, g, -63, a, p)
    medium = h_block(n, e, g, -44, a, p)
    thin = [
        ceil(10**5 * totalE(Marginal(n, 3, -63), e, j, "cos", a, p, g))
        for j in range(7)
    ]
    return tuple(
        tuple(max(0, z - y) for z, y in zip(t, strong)) for t in (thin, medium, quad)
    )


@cache
def surcharge_grid(D, a, p, o):
    w = fractions(D)[o]
    dev = [degraded(n, e, o, a, p) for n in (5, 6, 7, 8, 9) for e in (1, 2)]
    return tuple(
        sum(w[i] * max(t[i][r] for t in dev) for i in range(3)) / 10**5
        for r in range(7)
    )


@cache
def changed(D, a, p, o, k):
    base = moment_grid(FULL, (), -63, a, p, o)[k]
    return tuple(x + y for x, y in zip(base, surcharge_grid(D, a, p, o)))


@cache
def charge_fixed(D, a, j):
    return sum(
        w * dev("main", j, H - (D - 37), l, a) for (l, H, o), w in types(0).items()
    ) / (2 * WEIGHT)


@cache
def carry(p):
    return carried.LOW * (
        grid(6, p, "all")
        + 16
        * rr(
            rawgroup(
                lambda n: totalE(Marginal(n, 3, -63), 1, 6, "all", (), p, 35),
                2,
                False,
                FULL,
            )
        )
    )


@cache
def base(D, a, p):
    e = [0] + [
        rr(TAU / p, 2) * pure("main", j) + charge_fixed(D, a, j) / p
        for j in range(1, 7)
    ]
    t0 = rr(
        rawgroup(
            lambda n: totalE(Marginal(n, 3, -63), 0, 6, "tail", a, p, 35),
            1,
            False,
            FULL,
        )
    )
    return e, t0


def bound(cfg, p, lo, hi):
    D = 37 + cfg.mixed_deficit
    values = []
    for a in (target(1), target(2)):
        y, yo = (changed(D, a, p, o, lo) for o in (False, True))
        e, c = base(D, a, p)
        m = boundpoly(y, yo)
        values.append(rr(min(upperpoly(sos(x), m, e, "main") for x in CENTRES)) + c)
    z = min(values) + carry(p) + grid(6, p, "parity") + allowance_at(101, p, ())[hi]
    return WEIGHT * z**6 / (512 * 10**26)


if __name__ == "__main__":
    for D in (40,):
        compare(
            "concentrated" + str(D),
            [
                integrate(
                    Request(FULL, (), 63, 101, D - 37),
                    14,
                    limits=TIGHT,
                    method=bound,
                    verbose=True,
                )
            ],
        )
