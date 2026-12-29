from fractions import Fraction as F
from functools import cache
from math import ceil, floor, log, prod

from mixedcost import (
    change,
    common,
    gammas,
    lg,
    m,
    marked,
    rate,
    s,
    steps,
    threshold,
    upper,
)
from signedlag import maxvar
from tierprice import binary, projections, shape
from weightedgrid import charge

assert __debug__
Q = m.Q
counts = (11, 9, 7, 4)
B = 224 * F("85.5")
beta = F(".003")


@cache
def tail():
    def plane(w):
        return max(
            sum(
                F(m.bigexp(beta * w * (16 - abs(i)) ** 2), Q)
                for i in range(h - 8, 8, 2)
            )
            / 8
            for h in range(2)
        )

    return prod(plane(w) ** n for w, n in [(1, 32), (2, 96)]) * F(Q, m.explow(beta * B))


def missing(t, step, d):
    phi = F(9 * step, 1024 * 10**7)
    eps = t / phi - 1
    assert eps > 0
    y = F(ceil(10**12 * 2 * phi * (1025 + 1 / eps)), 10**12)
    assert y < beta
    c = 19400
    mean = 224 * (171 * F(".66") ** 31 + F(".033") / 2)
    extra = maxvar[d] * (F(m.bigexp(y * c), Q) - 1 - y * c) / c**2
    cap = tail() * F(Q, m.explow((beta - y) * c))
    return 8 * (y * B + lg(1 + y * mean + extra + cap))


def sign(i, d, step, t):
    w = F(4 * step, 3)
    if i == 8:
        return common(t) + F(9, 10) * (
            F(240, 512) * charge(step, rate) + F(192, 512) * charge(w, rate)
        )
    mass = rate if d == 7 else m.grade(d, 1)
    g = F(gammas[i], 100)
    price = marked(t, 1 + (i >= 9), g) - g * (mass + (i >= 9) * threshold)
    if i in (6, 7):
        a = [
            F(9, 10)
            * (F(304 - 16 * q, 512) * change(step, i) + F(144, 512) * change(w, i))
            for q in counts
        ]
        return (
            price
            + max(a)
            + lg(sum(upper(F(ceil(10**7 * (y - max(a))), 10**7)) for y in a))
        )
    return price + lg(F(12 if i >= 9 else 4))


@cache
def base(i, distances=False):
    d = i if i < 9 else i - 3
    step = steps[i]
    u = F(step, 10**6)
    z = 9 * u / 10
    phi = z / 1024
    t, td = m.raw(step, m.maxj[min(d, 7)], 1)
    t0 = F(ceil(t * 10**13), 10**7)
    assert t0 <= F(".096")
    face = 4 * F(step, 3)
    assert sum(counts) * 16 == 496 and step <= 110
    for w in (1, 2):
        assert (m.density * m.g(8 * w * u, True) / m.g(4 * w * u, False) ** 2) ** 8 < 9
    outer = F(
        m.product(
            [
                40 * Q,
                m.powup(m.up(m.density), (300 + 96) * 128 + 768),
                m.powup(m.full(z), 96),
            ]
        ),
        Q,
    )
    inside = [m.up(F(1000, 999)), m.bigexp(F(".1")), m.powup(m.up(m.density), 128 * 4)]
    v = (
        phi * 114688 * 135 / 2
        + 2 * phi * 400000
        + td * 496 * 12152 * F(85, 4)
        + t0 * 1090
        + z * (935000 + 41664 - 25033103)
    )
    if i == 8:
        inside.extend((m.powup(m.low(step), 240), m.powup(m.low(face), 192)))
    else:
        v += F(9, 10) * (240 * m.loglow(step, d) + 192 * m.loglow(face, d))
    v += sign(i, d, step, t0)
    if distances and d <= 6:
        v += lg(F(4, 3))
    v += missing(t, step, min(d, 7) if distances else 1)
    ref = outer**10 * F(m.product(inside), Q) ** 9 * F(m.full(4 * u), Q) ** 9
    return v, ref, t0


def price(i, L, distances=False):
    v, ref, t0 = base(i, distances)
    cost = v + t0 * L / F(".096")
    estimate = -float(cost) - (log(ref.numerator) - log(ref.denominator)) / 10
    a = F(floor(estimate * 10000) - 1, 10000)
    assert ref * upper(F(ceil(10**6 * (cost + a) * 10), 10**6)) < 1
    return F(Q, m.explow(a))


def check(L, distances=False):
    fixed = m.outside() + 80 * upper(-108) + F(1, 2**171)
    total = [fixed, fixed, fixed + F(1, 2**138)]
    for i in (8, 7, 10, 6, 9, 5, 4, 3, 2, 1):
        x = price(i, L, distances)
        z = F(9 * steps[i], 10**7)
        total[0] += x
        total[1] += x * binary(z)
        total[2] += x * binary(z) * shape(z)
        print(i, round(-log(float(x)), 4), flush=True)
    print("reflected", float(L), distances, [-log(float(t)) for t in total], flush=True)
    return total


if __name__ == "__main__":
    s.check()
    projections(104)
    budgets = [
        (False, 14, 1, F("91.19")),
        (True, 14, 0, F("90.35")),
        (True, F("15.8"), 1, F("90.17")),
        (True, F("16.4"), 2, F("90.40")),
    ]
    for distance, L, i, limit in budgets:
        totals = check(L, distance)
        assert totals[i] * upper(limit) < 1 and totals[i] * 2**130 < 1
        assert totals[0] * 2**108 < 1
