from fractions import Fraction as F
from functools import cache
from math import ceil, factorial, floor, log

import fewangle as a
import plainprice as p
from reflected import (
    Q,
    binary,
    charge,
    counts,
    lg,
    m,
    missing,
    projections,
    shape,
    upper,
)
from signtier import root

assert __debug__
profiles = (
    tuple(map(F, ("23.5", "60", "140", "4", ".07", ".11", "7", ".7", "15", ".15"))),
    tuple(map(F, ("25", "140", "1100", "4", ".20", ".35", "24", "1.4", "170", ".18"))),
)
K = F(".0013")
peak = F(".003")
ord2 = F(".032")
theta = F(".096")
steps = (0, 60, 64, 68, 72, 74, 80, 82, 100, 66, 70)
gamma = (0, 73, 70, 66, 62, 59, 52, 47, 0, 53, 49)
rate = 39
secondary = 32
value = 115248 * 12


def verify():
    old = a.K
    a.K = K
    try:
        a.projection()
    finally:
        a.K = old
    c = peak * 1140
    assert sum(
        c ** (j - 1) / factorial(2 * j) for j in range(1, 6)
    ) + 2 * c**5 / factorial(12) < F(2, 3)
    assert c < 4
    for h in a.activities:
        u = h / (1 + h)
        pin = 126 * h / (123 * (1 + h) ** 3)
        v = pin / (1 + pin)
        assert max(0, 3 * (u + v) - 1) * c <= 24 * F(".05")
        assert 15 * v - 30 * v * v >= 1 and v <= u <= F(1, 4)
        assert 1 / (4 * (1 - h * h)) + F(2, 1230) <= F(".283")


@cache
def line(profile, t, h):
    _, tr, sq, f, el, hp, *_ = profiles[profile]
    w = 2 * F(".283") * t * f
    assert 0 < w < 1
    heat = F(".283") * t * tr + sq * (lg(1 / (1 - w)) - w) / (2 * f * f)
    lo = h / (1 + h)
    hi = 1 / (4 * (1 - h * h)) + F(2, 1230)
    k = (hi + lo) / 2
    r = root((hi - lo) ** 2 / 4 + ord2 * k * k)
    d = (
        k * k * el
        + 2 * k * r * hp
        + f * r * r
        + 2 * F(".283") * t * (k * hp + f * r) ** 2 / (1 - w)
    )
    return heat + a.adj(h), lo / 2 + t * d, a.quartic(h) * K


def envelope(profile, y, h, x, t):
    c, b, d = line(profile, t, h)
    return c + b * x + d * x * x


@cache
def common(profile, t):
    old = a.price
    a.price = envelope
    a.ends.cache_clear()
    try:
        return a.cost(profile, profiles[profile][0], t)
    finally:
        a.price = old
        a.ends.cache_clear()


@cache
def marked(profile, t, n, g):
    lam, tr, sq, f, el, hp, h, v, q, al = profiles[profile]
    eta = g / (1 - g)
    x = 2 * p.B * t
    r = 1 - x * f
    delta = x * f / r
    if n == 1:
        delta = min(delta, x * v + x * x * min(q / 2, f * f) / r)
    k = eta * delta
    assert 0 < k < 1
    upper_tr = eta * n * (x * h + x * x * q / r)
    extra = upper_tr + (lg(1 / (1 - k)) - k) * eta**2 * x * x * n * q / (k * r) ** 2
    if n == 1:
        extra = min(extra, upper_tr * lg(1 / (1 - k)) / k)
    b = (
        1
        + x * el
        + (x * hp) ** 2 / r
        + eta * (root(n * al) + x * hp / r) ** 2 / (1 - k)
    )
    terms = x * tr / 2 + p.residual(t, f) * sq + extra / 2
    old = p.rates
    oldY = p.Y
    assert all(c >= 0 for _, c in old)
    p.rates = [(z * b, c) for z, c in old]
    p.Y = 51
    try:
        return terms + p.leading(t, lam)
    finally:
        p.rates = old
        p.Y = oldY


def logsum(values):
    top = max(values)
    return top + lg(sum(upper(F(ceil(10**7 * (x - top)), 10**7)) for x in values))


def bill(i, d, step, t, high, allocation):
    m0 = len(allocation)
    z = F(9, 10)
    if i == 8:
        return (common(0, t) + common(1, t)) / 2 + z * F(496, 512) * charge(
            step, rate
        ), True
    mass = rate if d == 7 else m.grade(d, 1)
    g = F(55 if high else gamma[i], 100)
    n = 1 + (i >= 9)
    v = (marked(0, t, n, g) + marked(1, t, n, g)) / 2 - g * (mass + (n - 1) * secondary)
    if not high and i in (6, 7):
        diff = m.loglow(step, d) - lg(F(m.low(step), Q))
        add = charge(step, secondary)
        items = allocation if i == 7 else (*allocation, 0)
        u = [z * (16 * q * diff + F(496 - 16 * q, 512) * add) for q in items]
        return v + logsum(u), True
    return v + lg(F(m0 * (m0 - int(d == 7)) if n == 2 else m0 + (d <= 6))), False


@cache
def price(i, high=False, L=F("13.61"), allocation=counts):
    assert sum(allocation) == 31
    d = i if i < 9 else i - 3
    step = 60 if high else steps[i]
    z = F(9 * step, 10**7)
    phi = z / 1024
    raw, td = m.raw(step, m.maxj[min(d, 7)], 1)
    t = F(ceil(raw * 10**13), 10**7)
    assert phi < raw and t <= theta
    v, grid = bill(i, d, step, t, high, allocation)
    v += phi * 114688 * 135 / 2 + 2 * phi * 400000 + td * 496 * 12152 * F(85, 4)
    v += t * (1090 + L / theta) + z * (value + 41664 - 25033103)
    v += missing(raw, step, min(d, 7))
    if grid:
        v += F(9, 10) * 496 * lg(F(m.low(step), Q))
    else:
        v += F(9, 10) * 496 * m.loglow(step, d)
    outer = F(
        m.product(
            [
                40 * Q,
                m.powup(m.up(m.density), (300 + 96) * 128 + 768),
                m.powup(m.full(z), 96),
            ]
        ),
        Q,
    ) * F(1000, 999)
    estimate = -float(v) - log(outer.numerator) + log(outer.denominator)
    g = F(floor(estimate * 10000) - 1, 10000)
    assert outer * upper(F(ceil(10**6 * (v + g)), 10**6)) < 1
    plain = F(Q, m.explow(g))
    return plain, plain * binary(z), plain * binary(z) * shape(z)


def sums(high, L):
    rows = range(8, 0, -1) if high else (8, 7, 10, 6, 9, 5, 4, 3, 2, 1)
    total = [F(0)] * 3
    for i in rows:
        v = price(i, high, L)
        print(i, *(round(-log(float(x)), 4) for x in v), flush=True)
        total = [a + b for a, b in zip(total, v, strict=True)]
    print(
        "higher openings" if high else "ordinary openings",
        *[-log(float(x)) for x in total],
        flush=True,
    )
    return total


if __name__ == "__main__":
    verify()
    projections(max(steps))
    ordinary = sums(False, F("13.61"))
    higher = sums(True, F("13.61"))

    targets = (0, 622, 681, 743, 808, 841, 943, 978, 1348, 712, 775)

    def check(L, mode, allocation=counts):
        total = m.outside() + 80 * upper(-108) + F(1, 2**171) + F(1, 2**136)
        if mode == 2:
            total += F(1, 2**138)
        middle = total
        for h in (True, False):
            for i in range(1, 9) if h else range(1, 11):
                factor = upper(F("-30.91") if h else F(targets[i], 1000))
                v = price(i, h, L, allocation)
                total += v[mode] * factor
                middle += v[0] * factor
        print(float(L), mode, -log(float(total)), -log(float(middle)), flush=True)
        return total, middle

    for j, limit in enumerate(["89.67", "91.28", "92.20"]):
        assert ordinary[j] * upper(F(limit)) < 1
    for j, limit in enumerate(["61.50", "62.59", "63.26"]):
        assert higher[j] * upper(F(limit)) < 1
    for L, mode, bound in [
        ("11.38", 0, "90.35"),
        ("13.55", 1, "90.15"),
        ("13.61", 2, "91.00"),
    ]:
        total, middle = check(F(L), mode)
        assert total * upper(F(bound)) < 1
        assert total * 2**130 < 1 and middle * 2**108 < 1
    for allocation in [(10, 8, 6, 4, 3), (10, 7, 6, 4, 3, 1), (9, 8, 6, 4, 3, 1)]:
        for L, bound in [("8.48", "92.36"), ("11.38", "90.20")]:
            total, middle = check(F(L), 0, allocation)
            assert total * upper(F(bound)) < 1 and total * 2**130 < 1
            assert total == middle
