from fractions import Fraction as F
from functools import cache
from math import ceil

from groups import (
    BASE,
    CELLS,
    J2,
    grid,
    moments,
    placements,
    quad,
    rank_bound,
    responses,
    weight,
    windows,
)
from hinge import (
    abs_sum,
    density,
    dotpoly,
    earlier,
    eps,
    eta,
    ev,
    exact,
    mag,
    mass,
    polypowers,
    weights,
    whole_density,
)
from schedule import LIMIT, PPB, polynomials
from separation import ceiling, image, survival


@cache
def norms(i):
    terms, correction = quad(i)
    linked = tuple(dotpoly(mass, t, True) for t in polypowers(terms, 6))
    g = mag(terms)
    e = 8 * correction * sum(c * exact[((j,) if j else ())] for j, c in enumerate(J2))
    link = 8 * correction * abs_sum(J2, mass)
    full = correction * mag(J2)
    return g, linked, e, link, full


@cache
def vector(k, places):
    step = 20 / weight(k)
    return tuple(v * step**j for j, v in enumerate(moments(k[1], places)))


def dot(p, z):
    return sum(a * x for a, x in zip(p, z, strict=True))


def fixed(k, u, p):
    f = u * weight(k)
    vals = [dot(p, vector(k, pos)) for pos in placements(k)]
    assert min(vals) >= 0
    return f * (earlier * whole_density * max(p[0], *vals) - p[0])


def partial(k, i, u, p, window):
    f = u * weight(k)
    normal = F(20, 512 * CELLS[i]) / weight(k)
    g, linked, e, link, full = norms(i)
    corr = F(LIMIT, 512 * CELLS[i])
    gridfee = f * dot(p, vector(k, (i,))) + corr * e
    assert gridfee >= 0
    base = earlier * density * max(f * p[0], gridfee) - f * p[0]
    absolute = tuple(map(abs, p))
    both = f * ev(absolute, g * normal) + corr * full
    one = (
        f
        * sum(
            c * m * normal**j
            for j, (c, m) in enumerate(zip(absolute, linked, strict=True))
        )
        + corr * link
    )
    if not window:
        base += earlier * (eps * both + 2 * eta * one)
    return base, 10 * earlier * both, both / weights[k], 2 * one / weights[k]


def fees(u, poly):
    p = tuple(v / u**j for j, v in enumerate(poly))
    base = u * p[0]
    known = sum(fixed(k, u, p) for k in grid)
    cost = norm = full = link = 0
    for k in windows:
        options = [partial(k, i, u, p, True) for (i,) in placements(k)]
        cost += max(t[0] for t in options)
        norm += max(t[1] for t in options)
        full = max(full, max(t[2] for t in options))
        link = max(link, max(t[3] for t in options))
    ratio = max(1, norm / 30537415881180805870269, full / 2**75, link / 48)
    loss = F(140, PPB) * (ratio + 1) + F(1, 2**76)
    resp = sum(
        rank_bound(
            b,
            [
                max(partial(k, i, u, p, False)[0] for (i,) in placements(k))
                for k in keys
            ],
        )
        for b, keys in responses.items()
    )
    return base, known, cost, resp, loss, ratio


def price(u, a, r):
    if u == 1:
        return LIMIT * max(0, BASE + r - a)
    return (1 - u) * image(max(0, (BASE + r - u * a) / (1 - u)))


def cap(u, a, budget):
    lo, hi = -(10**6), 10**6
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if price(u, a, F(mid, 10**6)) <= F(budget, PPB):
            lo = mid
        else:
            hi = mid
    assert price(u, a, F(lo, 10**6)) <= F(budget, PPB) < price(u, a, F(hi, 10**6))
    return lo


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    rows = list(polynomials())
    bound = []
    print(
        "thousandths for share and center, then ppb for constant, grid, windows, response, losses, total, then ratio in thousandths"
    )
    for u, a, p in rows:
        terms = fees(u, p)
        fee = ceil(sum(terms[:5]) * PPB)
        print(
            int(u * 1000),
            int(a * 1000),
            *[ceil(t * PPB) for t in terms[:5]],
            fee,
            ceil(1000 * terms[-1]),
        )
        bound.append((u, a, fee))
    for feeX in [0, 1463949, 1060207]:
        print(
            "response",
            feeX,
            "sufficient residual fees, residual caps in millionths, and totals at reference",
        )
        for u, a, fee in bound:
            cost = fee + feeX
            budget = ceiling(F(cost, PPB))
            if budget < 0:
                continue
            lim = cap(u, a, budget)
            t = ceil(survival(F(cost, PPB) + price(u, a, 0)) * PPB)
            print(int(u * 1000), int(a * 1000), budget, lim, t)


if __name__ == "__main__":
    main()
