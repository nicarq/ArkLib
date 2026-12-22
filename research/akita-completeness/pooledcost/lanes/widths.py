from fractions import Fraction as F
from functools import cache
from math import ceil

from allowance import fees
from assignment import reduction
from expanded import extra, width, worst
from groups import CELLS, QUAD, REF, SUM, TARIFF, combine, physical, scale
from halves import error, labels, reserve_by_class
from hinge import density, earlier, ev
from intervals import bound
from schedule import PPB, polynomials
from separation import survival
from tariffs import mag

from reference import half

RESERVE = 9000000
INCREMENTS = (3200000, 1500000, 1700000, 1600000, 5000000)


def variants():
    counts = {}
    for b in range(12):
        maximum = 4 if b == 6 else 5
        splits = []
        for d in range(maximum + 1):
            both = bound(b, d, False)[-1]
            one = bound(b, d, True)[-1]
            if both < 143:
                assert (b, d) == (6, 4) and both >= 85
                assert bound(b, d, False, 32768 // 3)[-1] >= 143
            if one >= 14:
                k = 0
            else:
                k = next(
                    m
                    for m in range(1, 10)
                    if bound(b, d, True, 32768 // (m + 1))[-1] >= 14
                )
            splits.append(k)
            counts[b, d] = k
        assert splits == sorted(splits)
        print("split limits", b, *splits)
    assert counts[6, 4] >= 2
    sets = [labels(b) for b in range(12)]
    vectors = {tuple(int(i in s) for s in sets) for i in range(1024)}
    assert len(vectors) == 24
    points = {(0,) * 12}
    for limit in range(1, 6):
        points = {
            tuple(i + j for i, j in zip(t, v, strict=True))
            for t in points
            for v in vectors
        }
        profiles = {
            tuple(counts[b, min(x, 4) if b == 6 else x] for b, x in enumerate(t))
            for t in points
        }
        print(
            "limit, vectors, choices, max split count",
            limit,
            len(points),
            len(profiles),
            max(map(sum, profiles)),
        )
        yield limit, profiles


@cache
def quadratic(i):
    a = QUAD[i][0] // 100 + 1
    b = QUAD[i][1] // 100
    c = max(
        ceil(F((z * 1000 - a) * 400**2 - b * t * 400, t * t))
        for t, z in enumerate(TARIFF[i], start=-4816)
        if t
    )
    assert c > 0
    assert all(
        scale(t, (a, b, c)) >= z * 1000 * 400**2
        for t, z in enumerate(TARIFF[i], start=-4816)
    )
    print("class, upper quadratic in millionths", i, a, b, c)
    coefficients = (a - REF[i], b, c)
    values = [scale(2 * j - 4816, coefficients) for j in range(len(half))]
    den = 10**6 * 400**2 * 512 * CELLS[i]
    powers = tuple(
        F(sum(z**k * n for z, n in zip(values, half, strict=True)), sum(half) * den**k)
        for k in range(7)
    )
    for _ in range(3):
        powers = combine(powers, powers)
    return powers, mag(tuple(F(t, 10**6) for t in coefficients))


def special(i, w, p):
    moments, norm = quadratic(i)
    n = w * ev(p, norm * F(20, 512 * CELLS[i]) / w)
    m = w * sum(
        c * z * (20 / w) ** j for j, (c, z) in enumerate(zip(p, moments, strict=True))
    )
    assert m >= 0 and n <= 2**70
    return earlier * (density * m + n * F(1, 2**85)) - w * p[0]


def charge(cap, profiles):
    u, a, p = next(polynomials())
    assert (u, a) == (1, F(3, 5)) and min(p) >= 0
    blocks = (*range(12), 14, 15, 29)
    assert SUM + worst({i: width(i) for i in range(5)}, blocks) == 779460356
    m = 2 if cap >= 4 else 0
    k = 779460356 + reserve_by_class(profiles, INCREMENTS) + m * RESERVE
    prior = sum(fees(F(SUM, k), p)[:5])
    weights = [F(width(i), k) for i in range(5)]
    unit = [extra(i, weights[i], p) for i in range(5)]
    base = F(k - SUM, k) * p[0] + worst(unit, blocks)
    split = [weights[i] + F(INCREMENTS[i], k) for i in range(5)]
    rise = [max(0, reduction(i, split[i], p) - unit[i]) for i in range(5)]
    ordinary = reserve_by_class(profiles, rise)
    assert set(physical(6)) == {1, 2, 3}
    increment = 0
    if m:
        increment = m * max(
            0,
            *(
                special(i, split[i] + F(RESERVE, k), p) - unit[i] - rise[i]
                for i in (1, 2, 3)
            ),
        )
    low = 72 * max(error(i, weights[i], 143, 14, p) for i in range(5))
    assert physical(14) == physical(15) == (3,) * 10 and physical(29) == (0,) * 10
    late = 10 * sum(
        error(i, weights[i], b, b, p) for i, b in [(3, 96), (3, 106), (0, 90)]
    )
    loss = earlier * (F(60, 2**160) + 10 * (F(1, 2**21) + F(1, 2**26) + F(1, 2**120)))
    charges = [prior, base, ordinary, increment, low, late, loss]
    total = ceil(PPB * sum(charges))
    joint = ceil(PPB * survival(F(1060207 + total, PPB)))
    print(
        "deficit, denominator, costs in ppb", cap, k, *(ceil(PPB * x) for x in charges)
    )
    print("image, both fees, joint ppb", total, 1060207 + total, joint)
    assert joint < 4000000


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for limit, profiles in variants():
        charge(limit, profiles)
