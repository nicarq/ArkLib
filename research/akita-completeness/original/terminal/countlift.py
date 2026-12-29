import itertools
from functools import cache, wraps

import orbitfield as of
import roleprice as rp
from countheat import constant, error, limit, linear, plans
from traceplane import (
    C,
    F,
    J,
    P,
    charge,
    endpoints,
    grade,
    inflation,
    limits,
    mass,
    pp,
    profiles,
    settings,
    theta,
)
from velocity import polynomial, price, scalar

assert __debug__
eps = F(".01")
alpha = 1 - eps
angular = F(".00108")
sigma = F(".283")
curvature = F(".27855")
lipschitz = F(".63")
base = F(".18")
factor = F("1.35")
rho = F(".01")


def variance():
    assert F(1, 4) / (1 - F(".32") ** 2) <= curvature < sigma
    assert angular < sigma - curvature
    assert plans[0] ** 4 <= base
    for a, b in itertools.pairwise(plans):
        assert b**4 <= factor * a**4
    for y in plans:
        c = y * y
        e = error(c)
        assert e <= error(0) and e * (1 + sigma * c) ** 2 <= limit
        for p, _ in pp.rates:
            v = p - F(2, 1230)
            r = 1 / p + c
            assert 0 < v < p and e * r < 1
            assert 1 / v - 1 / p >= e * r * r / (1 - e * r)
        p = curvature
        v = 1 / sigma + c
        assert e * v < 1
        q = e / (1 - e * v)
        a = 1 / p - 1 / sigma - q * v * v
        assert a > 0
        for r in (0, p):
            z = 1 - angular / sigma + c * r
            b = angular / sigma - q * v * z
            d = angular * (1 - angular / sigma) - q * z * z
            assert a * d >= b * b, (y, r)


@cache
def saving(t, g, n, a, tail):
    p = sigma if a else F(".2625")
    A, L, _, _ = limits(g, n, tail)
    f = 10 if n else 6
    f0 = pp.root(F(L, 2))
    s = 2 * p * t
    assert s * f0 < 1
    w = 2 * t * f
    old = p * t * A + (pp.lg(1 / (1 - s * f0)) - s * f0) * L / (2 * f0 * f0)
    T = L + 295 + 120 * n * g / (1 - g)
    main = (pp.lg(1 / (1 - s * f)) - s * f) * T / (2 * f * f)
    X = 2 * t * t * T
    assert plans[-1] ** 4 >= 2 * X and sigma * w < 1
    B = 12 * base + factor * X
    cap = 12 * constant + linear * X
    for u in (F(0), plans[-1] ** 2):
        assert sigma * limit * ((w + u) / (1 + sigma * u)) ** 2 <= rho * (1 - sigma * w)
    det = (
        sigma * (128 * error(0) * B + 2 * limit * X / (1 - sigma * w)) / (2 * (1 - rho))
    )
    lip = lipschitz**2 * (12 * w + pp.root(12 * B)) / 246
    extra = 0 if a else pp.rates[-1][1]
    return old - alpha * (main + cap + det + lip + extra)


@cache
def budget(i, h, j):
    P.steps = P.steps[:i] + (j,) + P.steps[i + 1 :]
    grade.cache_clear()
    t, g, n = grade(i, h)
    gain = min(
        saving(t, g, n, a, z)
        for a in range(1 if n else 2)
        for z in (0, 1)
        if 2 * t * (sigma if a else F(".2625")) * pp.root(F(limits(g, n, z)[1], 2)) < 1
    )
    delta, cost = charge(t)
    variation = F(".127") * t * t * 72 / (eps * 17)
    return (
        t,
        gain + inflation(t) - t * mass * cost - 12 * F(".45") * eps - variation,
        t * delta / theta,
    )


def profits():
    old = P.steps
    try:
        with settings():
            C.Jbound = J
            data = {}
            for e, r, h, i, j, x, q, saving in endpoints():
                t, b, d = budget(i, h, j)
                if e == 1:
                    q = profiles[r][1]
                slack = b + t * mass * (2 * q * alpha + saving) - d * (F("7.03") + x)
                key = e, r, h, i, j
                data[key] = min(data.get(key, slack), slack)
            return data
    finally:
        P.steps = old
        grade.cache_clear()


def adjust(fn, e, data):
    @wraps(fn)
    def bound(r, h, i, j, *args):
        return fn(r, h, i, j, *args) * P.upper(-data[e, r, h, i, j])

    return bound


def clear():
    of.angular.cache_clear()
    of.params.cache_clear()
    rp.price.cache_clear()
    price.cache_clear()
    grade.cache_clear()


def check():
    scalar()
    variance()
    rp.parameters()
    rp.constants()
    data = profits()
    old = P.steps
    previous = rp.price, of.envelope, of.err
    branches = rp.central, rp.negative, rp.aux
    try:
        with settings():
            C.Jbound = J
            clips = rp.screens()
            clear()
            rp.price = price
            of.envelope = polynomial
            of.err = angular
            rp.central, rp.negative, rp.aux = (
                adjust(fn, e, data) for e, fn in enumerate(branches)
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
                    )
                )
            )
            for term, exponent, bits in ((rare, "90.84", 130), (common, "75.72", 108)):
                v = out + (term + tail) * P.upper(F(".001"))
                print(exponent, float(v * P.upper(F(exponent))))
                assert v * P.upper(F(exponent)) < 1
                assert 2 * v * 2**bits < 1
    finally:
        P.steps = old
        rp.central, rp.negative, rp.aux = branches
        rp.price, of.envelope, of.err = previous
        clear()


if __name__ == "__main__":
    check()
