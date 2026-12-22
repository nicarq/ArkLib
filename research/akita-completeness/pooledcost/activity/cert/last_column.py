import itertools
from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import ceil

from common_report import PPB, TIGHT, compare
from estimates import interior, pieces, principal_at, score
from measure import bounded, clipped, late, moment_grid, shifted, sos
from observations import (
    SPECIAL,
    TAU,
    Marginal,
    Q,
    carried,
    grid,
    positions,
    probabilities,
    pure,
    reference,
    rr,
    sharper,
    target,
)
from phases import totalE
from resources_bound import allowance_at, edge_cost, splitheight

DENSITY4 = F(2**32, Q) ** 4
ERROR4 = F(9, 2 * Q**2)


@cache
def opening4():
    v = Counter(56 * (u * u + v * v) - 2408 for u in range(-8, 8) for v in range(-8, 8))
    m = tuple(
        F(sum(x * y * (a + b) ** r for a, x in v.items() for b, y in v.items()), 16**4)
        for r in range(7)
    )
    assert (
        min(m) >= 0 and m[1] == 0 and m[2] == 4744768 and m[6] == 1449293788918905438208
    )
    return m


@cache
def groups(cfg, d):
    seen = Counter()
    for j in range(232, 240):
        for i in (0, 1):
            p = 171 * j % 512 + 512 * i
            w = 171 * (j - d) % 512 + 512 * i
            seen[
                w // 64,
                late(cfg.late_rows)[(576 + w) // 128 % 8],
                bounded(64 + w // 32, 0, cfg.excluded_openings),
            ] += 1
            _, _, plane, m = positions(p)[0]
            assert plane == 1 and len(m) in (16, 28)
    assert sum(seen.values()) == 16
    assert min(late(cfg.late_rows)) >= 4 and cfg.mixed_deficit > 0
    return tuple((n, e, k) for (_, n, e), k in seen.items())


@cache
def prices(c):
    m = opening4()
    q = tuple(y * 2**i for i, y in enumerate(reference("main")))
    poly = sos(c)
    z = shifted(shifted(poly, m), q)
    assert min(z) >= 0
    return z, shifted(tuple(map(abs, poly)), m)


@cache
def standalone(cfg, p):
    def estimate(d, j, kind, a):
        return (
            sum(
                k * totalE(Marginal(n, 4, -cfg.low_bits), e, j, kind, a, p, k)
                for n, e, k in groups(cfg, d)
            )
            / 16
        )

    md = cfg.mixed_deficit
    values = []
    v = "main"
    for a in (target(1), target(2)):
        y = [estimate(1, j, "cos", a) for j in range(7)]
        error = [0] + [
            rr(TAU / p, 2) * pure(v, r)
            + max(sharper(v, r, H, md, 1, a) for H in (16, 28)) / p
            for r in range(1, 7)
        ]
        costs = []
        for c in range(0, 7201, 400):
            z, g0 = prices(c)
            costs.append(sum(y[j] * z[j] + error[j] * g0[j] for j in range(7)))
        values.append(
            rr(min(costs)) + grid(6, p, "parity") + rr(estimate(1, 6, "tail", a))
        )
    carry = carried.LOW * (grid(6, p, "all") + 16 * rr(estimate(2, 6, "all", ())))
    high = max(
        z + min([F(508)] + [edge_cost(t, 0) for t in vals])
        for w, z, vals in splitheight(cfg.high_deficit, p, cfg.excluded_openings)
    )
    moment = DENSITY4 * (min(values) + carry + high) ** 6 + ERROR4 * 80000**6
    return F(8 * 257, 512 * 10**26) * moment


def last(cfg, steps=16, limits=TIGHT):
    assert SPECIAL and 108 in cfg.excluded_openings
    cfg.check()
    values = []
    base = []
    for l, u in itertools.pairwise(limits):
        raw = [(p, score(cfg, p, l, u - 1)) for p in probabilities(steps, 14)]
        test = [(p, b + standalone(cfg, p)) for p, b in raw]
        result = ceil(PPB * test[0][1]), ceil(PPB * clipped(test)) + 1
        values.append(result)
        base.append((ceil(PPB * raw[0][1]), ceil(PPB * clipped(raw)) + 1))
        print("sum", l, u - 1, *result, flush=True)
    print("extra at 1", ceil(PPB * standalone(cfg, F(1))))
    compare("direct" + str(cfg.excluded_openings), values)
    compare("alternative" + str(cfg.excluded_openings), base, True)
    for memo in (moment_grid, pieces, principal_at, allowance_at):
        memo.cache_clear()


if __name__ == "__main__":
    print(opening4())
    for end in (None, 65, 109):
        last(interior(108, 36, end))
    last(interior(108, 31))
