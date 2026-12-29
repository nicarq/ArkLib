from fractions import Fraction as F
from functools import cache

import countlift as cl
import orbitfield as of
import roleprice as rp
import velocity
from spectrumcap import op, second
from traceplane import (
    C,
    J,
    P,
    geometry,
    grade,
    inflation,
    limits,
    mass,
    pp,
    settings,
    theta,
    unit,
)

assert __debug__
alpha = F(".99")
peak = F(8, 33)
response = F("3.45")
late = F(1)
original_params = of.params


def constants():
    assert op[2] == 6468
    assert 128 * F(".091") * (response + late) <= 53
    assert 2 * 128 * F(".091") * response <= 81
    assert F(".63") * 128 / 123 <= F(".66")
    for j in range(250, 325, 5):
        a = F(j, 1000)
        pin = F(126, 123) * a / (1 + a) ** 3
        assert pin / (1 + pin) <= F(".15")
        assert pin * P.upper(F(".5")) <= a
    assert P.upper(F(".5")) <= 1 + F(".5") + F(".8") * F(".25")
    assert 4 * peak < 1


@cache
def fixed(t):
    w = 2 * t * F("21.25") / 10**6

    def d(j):
        assert 0 <= w * op[j] < 1
        return 1 / (1 - w * op[j]) - 1

    def g(j):
        return (
            12152
            * F("21.25")
            * j
            * w
            * second[j]
            / (2 * 10**6 * (1 - w * op[j]) * mass)
        )

    delta = d(2)
    assert t * (1 + delta) < theta
    cost = delta * (1090 / mass - unit * 4760 * 1904)
    for k, p, m, N, _ in geometry():
        assert p == 1 or m == 0
        z = d(m)
        assert 0 <= z <= delta
        cost += N * (unit * (k - m) * (4816 * z - 56 * delta) + g(m))
    return delta, cost


def bounds(t, g, n):
    assert 0 < t <= F(".091")
    assert (1 - g * n / 12) * 81 >= 53
    rate = t / alpha

    def k(R, U):
        assert 0 <= U <= F(".5")
        pin = F(".15") * (1 + F(".8") * U)
        return (
            31
            - 128 * peak
            + F(".66")
            + 4 * peak * (1 + pin)
            + 64 * peak * (1 - peak) * R
        )

    return t * (
        response * k(rate * F("1.60"), rate)
        + late * k(rate * F("2.10") / (1 - g), rate * F("1.35") / (1 - g))
    )


@cache
def gain(t, g, n):
    return min(
        cl.saving(t, g, n, a, z)
        for a in range(1 if n else 2)
        for z in (0, 1)
        if 2 * t * (cl.sigma if a else F(".2625")) * pp.root(F(limits(g, n, z)[1], 2))
        < 1
    )


@cache
def budget(i, h, j):
    P.steps = P.steps[:i] + (j,) + P.steps[i + 1 :]
    grade.cache_clear()
    t, g, n = grade(i, h)
    delta, cost = fixed(t)
    return (
        t,
        gain(t, g, n) + inflation(t) - t * mass * cost - bounds(t, g, n),
        t * delta / theta,
    )


def slope(i):
    assert 0 <= i < 15
    return peak - F(250 + 5 * i, 1250 + 5 * i)


@cache
def params():
    return tuple(
        (z + 53 * slope(i), m, b) for i, (z, m, b) in enumerate(original_params())
    )


@cache
def price(t, q, g, n, Y, k, b, d, contrast, tail):
    result = velocity.price(t, q, g, n, Y, k, b, d, contrast, tail)
    if n:
        return result
    tr, sq, c, w = limits(g, n, tail)
    s = F(".566") * t
    f = pp.root(F(sq, 2))
    rate = rp.ratio(s, f, c, w) + F("1.9") * s
    test = (
        s
        * contrast
        * (rate + s * pp.root(w) / (1 - s * f) * F(1, 6) * pp.root(d) * 1024)
    )
    if test < 1:
        correction = cl.saving(t, g, n, 1, tail) - gain(t, g, n)
        assert correction >= 0
        trial = (
            of.angular(t, q, Y, tr, sq, c, w, b, d)
            + 2 * pp.lg(1 / (1 - s * contrast * rate))
            - 3 * F(".525") * t * min(contrast, 15) / 2
            - correction
        )
        return min(result, trial)
    return result


def clear():
    of.angular.cache_clear()
    original_params.cache_clear()
    params.cache_clear()
    velocity.original.cache_clear()
    velocity.price.cache_clear()
    price.cache_clear()
    grade.cache_clear()


def check():
    constants()
    cl.variance()
    velocity.scalar()
    rp.parameters()
    rp.constants()
    old = P.steps
    branches = rp.central, rp.negative, rp.aux
    rates = pp.rates
    previous = rp.price, of.envelope, of.err, cl.budget
    try:
        cl.budget = budget
        data = cl.profits()
        with settings():
            C.Jbound = J
            clips = rp.screens()
            clear()
            rp.price = price
            of.envelope = cl.polynomial
            of.err = cl.angular
            of.params = params
            assert len(rates) == 16
            pp.rates = [rates[0]] + [
                (p, z + 81 * slope(i)) for i, (p, z) in enumerate(rates[1:])
            ]
            rp.central, rp.negative, rp.aux = (
                cl.adjust(fn, e, data) for e, fn in enumerate(branches)
            )
            rare, common, tail = rp.calculation()
            out = (
                P.m.outside()
                + clips
                + sum(
                    F(1, 2**j)
                    for j in (
                        171,
                        136,
                        140,
                        140,
                        145,
                        200,
                        147,
                        152,
                        160,
                        142,
                        142,
                        182,
                        144,
                        140,
                    )
                )
            )
            for term, exponent, bits in ((rare, "91.11", 130), (common, "75.66", 108)):
                v = out + (term + tail) * P.upper(F(".001"))
                print(exponent, float(v * P.upper(F(exponent))))
                assert v * P.upper(F(exponent)) < 1
                assert 2 * v * 2**bits < 1
    finally:
        P.steps = old
        rp.central, rp.negative, rp.aux = branches
        rp.price, of.envelope, of.err, cl.budget = previous
        of.params = original_params
        pp.rates = rates
        clear()


if __name__ == "__main__":
    check()
