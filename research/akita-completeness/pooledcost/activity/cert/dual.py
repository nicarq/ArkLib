import os
import subprocess
from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import ceil

from common_report import compare
from estimates import CENTRES, FULL, Request, integrate
from last_column import DENSITY4, ERROR4, prices
from marginal_profiles import NARROW
from measure import (
    bounded,
    boundpoly,
    grouped_cost,
    h_block,
    late,
    sizes,
    sos,
    upperpoly,
)
from observations import (
    CHARGES,
    ORD,
    SPECIAL,
    TAU,
    WEIGHT,
    WIDE,
    Marginal,
    band,
    carried,
    grid,
    mixup,
    pure,
    rr,
    sharper,
    target,
)
from phases import totalE
from resources_bound import (
    allowance_at,
    dense_shift,
    edge_cost,
    maxhigh,
    rawcurve,
    splitheight,
)

LOW = 119
CASE = os.environ.get("PAIR_PROFILE", "dual")
assert CASE in ("dual", "dual45", "dual47dead", "extinguished")
OMIT_ACTIVE = CASE != "dual45"
PENALTIES = 1 if CASE in ("dual47dead", "extinguished") else 2


@cache
def late_groups():
    return tuple(
        (j, (576 + 64 * j) // 128 % 8, bounded(64 + 2 * j, 1, ())) for j in range(16)
    )


@cache
def profiles(o):
    dictionary = {}
    layouts = set()
    for r in range(108, 109) if SPECIAL else range(66, 109):
        for q in range(66, 109):
            if r == q:
                continue
            omit = ((r, q) if abs(r - q) == 1 else (r,)) if OMIT_ACTIVE else ()
            rows = tuple(t for t in FULL if t not in omit)
            layout = []
            for n, g in zip(late(rows), grouped_cost((r, q), o)):
                key = n, tuple(sorted(g.items()))
                layout.append(dictionary.setdefault(key, len(dictionary)))
            layouts.add(tuple(layout))
    return tuple(dictionary), tuple(sorted(layouts))


@cache
def robust_grid(a, p, o):
    classes, layouts = profiles(o)
    numbers = [len(classes), len(layouts)]
    for n, terms in classes:
        values = None
        for extra in (0, 1, 3):
            current = [0] * 7
            for (e, g), w in terms:
                v = h_block(n + extra, e, g, -LOW, a, p)
                current = [x + y * w for x, y in zip(current, v)]
            values = current if values is None else list(map(min, values, current))
            numbers.extend(values)
    for row in layouts:
        numbers.extend(row)
    raw = subprocess.run(
        ["./twoloss"],
        input=" ".join(map(str, numbers)),
        text=True,
        capture_output=True,
        check=True,
    ).stdout
    direct = [tuple(map(int, line.split())) for line in raw.splitlines()]
    assert len(direct) == 7 and all(len(z) == 66 for z in direct)
    return tuple(
        tuple(F(v, 2 * (ORD if o else WEIGHT) * 10**5) for v in z) for z in zip(*direct)
    )


@cache
def extra_layouts(offset):
    weights = sizes(64, offset, False)
    ans = set()
    for r in range(108, 109) if SPECIAL else range(66, 109):
        for q in range(66, 109):
            if r == q:
                continue
            omit = ((r, q) if abs(r - q) == 1 else (r,)) if OMIT_ACTIVE else ()
            n = late(tuple(i for i in FULL if i not in omit))
            rows = Counter()
            for j, t, e in late_groups():
                f = bounded(64 + 2 * j, 1, (r, q)) if offset == 2 else 0
                rows[n[t], f] += weights[j][1]
            ans.add(tuple(sorted(rows.items())))
    return tuple(ans)


@cache
def late_norm(p, a, offset):
    def price(n, e):
        return ceil(
            10**5 * totalE(Marginal(n, 4, -LOW), e, 6, "tail" if a else "all", a, p, 35)
        )

    rates = {
        (n, e): price(n, e)
        for n, e in {x for row in extra_layouts(offset) for x, w in row}
    }
    hi = max(sum(w * rates[x] for x, w in row) for row in extra_layouts(offset))
    return rr(F(hi, 2 * WEIGHT * 10**5))


@cache
def penalty(p):
    v = maxhigh(61, 19, p)[0]
    e = max(0, rr(rawcurve("E", 4816) / p) - rr(dense_shift() / p))
    return F(248456, 100000) * carried.SCALE * max(0, v[4] - v[5]) + carried.SLOPE * e


@cache
def side_fee(p):
    if not SPECIAL:
        return F()
    rows = FULL[:-2]
    n = late(rows)

    def estimate(d, j, kind, a):
        group = Counter()
        for v in range(232, 240):
            for t0 in (0, 1):
                w = 171 * (v - d) % 512 + 512 * t0
                group[w // 64, n[(576 + w) // 128 % 8]] += 1
        rows = []
        for (_, l), k in group.items():
            values = [
                k * totalE(Marginal(l, 4, -LOW), e, j, kind, a, p, k) for e in (0, 1)
            ]
            rows.append(values)
        return (sum(v for u, v in rows) + max([0] + [u - v for u, v in rows])) / 16

    values = []
    for a in [target(1), target(2)]:
        y = [estimate(1, j, "cos", a) for j in range(7)]
        error = [0] + [
            rr(TAU / p, 2) * pure("main", r)
            + max(sharper("main", r, H, 11, 1, a) for H in (16, 28)) / p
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
        for w, z, vals in splitheight(19, p, ())
    ) + PENALTIES * penalty(p)
    moment = DENSITY4 * (min(values) + carry + high) ** 6 + ERROR4 * 80000**6
    return F(8 * 257, 512 * 10**26) * moment


@cache
def dual_at(p):
    cost = Counter()
    for j in range(512):
        cost[(171 * (j - 2) % 512) // 32] += CHARGES[band(j)]
    delta = PENALTIES * penalty(p)
    maximum = max(
        z + min([F(508)] + [edge_cost(t, 0) for t in vals])
        for w, z, vals in splitheight(19, p, ())
    )
    inc = F(max(cost.values()), WEIGHT) * ((maximum + delta) ** 6 - maximum**6)
    level = tuple(rr(q**6 + inc) for q in allowance_at(19, p, ()))
    carry = carried.LOW * (grid(6, p, "all") + 16 * late_norm(p, (), 2))
    tests = []
    for a in (target(1), target(2), (target(1)[0], F(9, 2))):
        y, yo = [robust_grid(a, p, o) for o in (False, True)]
        e = mixup("main", p, 11, a)
        extra = carry + late_norm(p, a, 1) + grid(6, p, "parity")
        tests.append((y, yo, e, extra))
    return tests, level


def dual_cost(cfg, p, lo, hi):
    tests, high = dual_at(p)
    z = (
        min(
            rr(
                min(
                    upperpoly(sos(c), boundpoly(y[lo], yo[lo]), e, "main")
                    for c in CENTRES
                )
            )
            + extra
            for y, yo, e, extra in tests
        )
        + high[hi]
    )
    return side_fee(p) + WEIGHT * z**6 / (512 * 10**26)


if __name__ == "__main__":
    assert WIDE
    if CASE != "dual":
        assert SPECIAL == (CASE == "extinguished")
    for d in (1, 2):
        for missing in range(66, 108):
            impacts = set()
            for j in range(232, 240):
                for side in (0, 1):
                    w = 171 * (j - d) % 512 + 512 * side
                    if not bounded(64 + w // 32, 0, (missing, 108)):
                        impacts.add(w // 64)
            assert len(impacts) <= 1
    for r in range(66, 109):
        for s in range(r + 1, 109):
            if s - r > 1:
                assert (
                    len(
                        {
                            i
                            for i in range(1024)
                            if any(
                                16768 + 11 * i < 256 * (q + 1)
                                and 16778 + 11 * i >= 256 * q
                                for q in (r, s)
                            )
                        }
                    )
                    >= 48
                )
    label = (
        "dual" + str(SPECIAL)
        if CASE == "dual"
        else "extinct"
        if CASE == "extinguished"
        else CASE
    )
    steps = 32 if CASE == "dual" else 40
    compare(
        label,
        [
            integrate(
                Request(FULL, (107, 108), LOW, 19, 11),
                steps,
                limits=NARROW,
                method=dual_cost,
                verbose=True,
            )
        ],
    )
