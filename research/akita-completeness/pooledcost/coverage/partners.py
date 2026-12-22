from fractions import Fraction as F
from functools import cache
from math import ceil

from allowance import dot, fees, norms
from discount import CUT, DELTA, EPS, RETRY, B
from expanded import extra, rows, width, worst
from groups import (
    CELLS,
    REF,
    SUM,
    TARIFF,
    count,
    moments,
    physical,
    placements,
    windows,
)
from halves import error, half, labels, reserve_by_class
from hinge import density, earlier, ev, weights, whole_density
from intervals import bound
from offers import LIMIT, PRICE, UNIT, hull
from schedule import LIMIT as SLOPE
from schedule import PPB, polynomials
from separation import response
from weights import LOSS, apply, front, integrate_response
from widths import INCREMENTS, RESERVE, special


def scaled():
    fees = []
    for pair in [*front(), (0, 0)]:
        data = integrate_response(pair)
        fees.append(ceil(PPB * (LOSS + apply(data, lambda x: response(CUT * x)))))
        print("weight pair, scaled response ppb", *pair, fees[-1])
    print("response caps 19 and 47 ppb", fees[-1], max(fees))
    return fees[-1]


@cache
def increment(i):
    m = CELLS[i]
    assert i != 4
    nums, den, _ = hull(i, TARIFF[i])
    h = max(
        F(nums[x], PRICE * den[x]) - F(3 * (m - 1) * t, m * UNIT)
        for x, t in zip(range(LIMIT, m * LIMIT + 1, m - 1), TARIFF[i], strict=True)
    )
    value = (h + F(2 * m - 3, m) * F(REF[i], 10**6)) / 64
    assert h >= 0
    print(
        "class, constant and increment in billionths",
        i,
        ceil(h * PPB),
        ceil(value * PPB),
    )
    return value


def verify_companions(b):
    start = 10 * b
    keys = set()
    for u in range(start, start + 10):
        i = physical(b)[u - start]
        assert u % 64 not in keys and i < 4
        keys.add(u % 64)
        peers = [t for t in range(u % 64, 300, 64) if t != u]
        assert len(peers) == CELLS[i] - 1 <= 4
        assert all(physical(t // 10)[t % 10] == i for t in peers)
        positions = [t // 10 for t in peers]
        if b == 6:
            assert positions in (
                [12, 18, 25],
                [12, 19, 25],
                [0, 12, 19, 25],
                [0, 13, 19, 25],
                [0, 13, 19, 26],
            )
        else:
            assert b == 9 and positions in (
                [2, 15, 21, 28],
                [2, 15, 22, 28],
                [3, 15, 22, 28],
                [3, 16, 22, 28],
                [3, 16, 22, 29],
            )
        chosen = [x for x in positions if count(x) == 10]
        assert len(chosen) <= 2 and all(
            x in (12, 13, 16, 18, 19, 21, 22) for x in chosen
        )


def tests(cap, b, n):
    assert not labels(6) & labels(9)
    limits = [cap] * 12
    if b == 6:
        assert cap in (5, 6) and n == cap - 3
        limits[9] = 5
        counts = {6: 10 - n, 8: cap - 3, 9: 3}
    else:
        assert (cap, b, n) == (6, 9, 2)
        limits[6] = 0
        counts = {8: 3, 9: 2}
    special_count = int((cap, b) == (6, 6))
    for j, dmax in enumerate(limits):
        first = n if b == j else 0
        h = counts.get(j, 0)
        for k in range(first, 10):
            for d in range(dmax + 1):

                def exponent(single, j=j, d=d, k=k):
                    bits = bound(j, d, single)[-1]
                    if k:
                        bits = max(bits, bound(j, d, single, 32768 // (k + 1))[-1])
                    return bits

                if k < first + h:
                    minimum = 85 if special_count and j == b and k == first else 140
                    assert exponent(False) >= minimum, (cap, j, k, d, minimum)
                else:
                    assert exponent(False) >= 143 and exponent(True) >= 14, (
                        cap,
                        j,
                        k,
                        d,
                    )
    split = tuple(counts.get(j, 0) for j in range(12))
    assert all(not a or rows(j) == 10 for j, a in enumerate(split))
    return special_count, [split]


def mean(kind, i, w, p):
    return w * dot(p, [(20 / w) ** j * z for j, z in enumerate(moments(kind, (i,)))])


def whole(i, w, p):
    return earlier * whole_density * max(w * p[0], mean("whole", i, w, p))


def marginal(i, w, p, both, one):
    return extra(i, w, p) + w * p[0] + error(i, w, both, one, p)


def window(k, i, w, p):
    g, linked, e, link, full = norms(i)
    d = 512 * CELLS[i]
    step = F(20, d) / w
    corr = F(SLOPE, d)
    grid = mean("res", i, w, p) + corr * e
    both = w * ev(p, g * step) + corr * full
    single = w * dot(p, [t * step**j for j, t in enumerate(linked)]) + corr * link
    assert min(grid, both, single) >= 0
    return (
        earlier * density * max(w * p[0], grid),
        10 * earlier * both,
        both / weights[k],
        2 * single / weights[k],
    )


def supplements(b, n, w, p):
    active = set(physical(b))
    group = lambda i: whole(i, w, p)
    fixed = n * (
        2 * max(group(i) for i in active)
        + max(marginal(i, w, p, 143, 14) for i in active)
    )
    if b == 9:
        fixed += n * max(marginal(i, w, p, 95, 95) for i in active)
    targets = (25, 26) if b == 6 else (28,)
    fees = norm = peak = pair = 0
    for t in targets:
        assert count(t) == 4 and sum(k[0] == t for k in windows) == 6
        fees += 4 * max(group(i) for i in physical(t))
    for k in windows:
        if k[0] not in targets:
            continue
        allowed = [window(k, i, w, p) for (i,) in placements(k)]
        fees += max(r[0] for r in allowed)
        norm += max(r[1] for r in allowed)
        peak = max(peak, max(r[2] for r in allowed))
        pair = max(pair, max(r[3] for r in allowed))
    ratio = max(1, norm / 30537415881180805870269, peak / 2**75, pair / 48)
    return 2 * fixed, 2 * fees, 2 * (F(140, PPB) * (1 + ratio) + F(1, 2**76))


def price(cap, b, n, k, v, a, x):
    verify_companions(b)
    special_count, profiles = tests(cap, b, n)
    center = CUT * (B + sum(sorted(map(increment, physical(b)), reverse=True)[:n]))
    print(
        "deficit, block, omitted, reference millionths", cap, b, n, ceil(center * 10**6)
    )
    assert center <= a
    p = next(p for t, c, p in polynomials() if t == 1 and c == a)
    assert min(p) >= 0
    blocks = (*range(12), 14, 15, 29)
    assert SUM + worst([width(i) for i in range(5)], blocks) == 779460356
    total = (
        779460356
        + reserve_by_class(profiles, INCREMENTS)
        + special_count * RESERVE
        + 8 * n * v
    )
    print(
        "sizes, scaled minimum, denominator, extra weight",
        total,
        ceil(CUT * total),
        k,
        v,
    )
    assert CUT * total <= k
    prior = fees(F(SUM, k), p)
    weights = [F(width(i), k) for i in range(5)]
    unit = [extra(i, weights[i], p) for i in range(5)]
    assert min(unit) >= 0
    split = [weights[i] + F(INCREMENTS[i], k) for i in range(5)]
    rise = [
        max(0, half(i, split[i], p) + earlier * F(2**120, 2**140) - unit[i])
        for i in range(5)
    ]
    ordinary = reserve_by_class(profiles, rise)
    premium = 0
    if special_count:
        premium = max(
            0,
            *(
                special(i, split[i] + F(RESERVE, k), p) - unit[i] - rise[i]
                for i in set(physical(6))
            ),
        )
    low = 72 * max(error(i, weights[i], 143, 14, p) for i in range(5))
    assert physical(14) == physical(15) == (3,) * 10 and physical(29) == (0,) * 10
    late = 10 * sum(
        error(i, weights[i], r, r, p) for i, r in [(3, 96), (3, 100), (0, 95)]
    )
    loss = earlier * (F(50, 2**160) + 10 * (F(1, 2**34) + F(2, 2**41) + F(1, 2**120)))
    fixed, win, ex = supplements(b, n, F(v, k), p)
    charges = [
        sum(prior[:4]) - F(SUM, k) * p[0],
        worst(unit, blocks),
        ordinary,
        premium,
        low,
        late,
        fixed,
        win,
    ]
    assert min(charges) >= 0
    y = ceil(PPB * (p[0] + CUT * sum(charges) + prior[4] + loss + ex))
    joint = ceil(PPB * (EPS + RETRY * (DELTA + F(x + y, PPB))))
    print(
        "ppb before scaling, then losses",
        *(ceil(PPB * t) for t in [p[0], *charges, prior[4], loss, ex]),
    )
    print("image, response, combined, exhaustion ppb", y, x, x + y, joint)
    assert joint <= 4000000


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    x = scaled()
    price(5, 6, 2, 730000000, 3500000, F(3, 5), x)
    price(6, 6, 3, 750000000, 3000000, F(31, 50), x)
    price(6, 9, 2, 750000000, 5000000, F(31, 50), x)
