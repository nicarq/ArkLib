from functools import cache
from math import factorial

import orbitfield as of
import roleprice as rp
from balanced import F, limits, pp

assert __debug__
rho = F(".875")


def scalar():
    for i in range(250, 325, 5):
        p = F(i, i + 1000)
        for k in (0, 1, 2):
            t = ((1 - p) * (k + 1) - p * 2 ** (2 * k + 1)) / factorial(2 * k + 3)
            v = (
                (2 * p * (1 - p) + p * p * 2 ** (2 * k - 1)) / factorial(2 * k)
                if k
                else 1
            )
            assert abs(t) <= (1 - 3 * p) * v / 6
        assert F(4, 7 * 8 * 9) <= p * (1 - 3 * p) / 6
        assert 4 * (1 - p) < p * 128
    v = [F("1.05"), 1, 1, 1, 1, F(".53")]
    s, t, u = [sum(y**k for y in v) for k in (2, 4, 6)]
    for i in range(6000):
        a = F(i, 1000)
        b = a + F(1, 1000)
        assert 9 * 4 * (6 * a * a + t) ** 2 >= 40 * rho * rho * (6 * b + s) * (
            6 * b**3 + u
        ), i


@cache
def coeff(t, sq, c, w):
    s = 2 * t * of.var
    a = pp.root(F(sq + 295))
    a /= 1 + s * a
    b = 6 / (1 - 6 * s)
    f = pp.root(F(sq, 2))
    j = 1 / (1 - s * f)
    comp = c + s * j * w
    K = (a + b) / 2
    assert comp <= b
    return K * pp.root(1 - rho * rho), comp, K + b


def polynomial(t, tr, sq, c, w, b, d):
    f = pp.root(F(sq, 2))
    s = 2 * t * of.var
    assert s * f < 1
    H = s * tr / 2 + (pp.lg(1 / (1 - s * f)) - s * f) * sq / (2 * f * f)
    val = []
    cross, comp, upper = coeff(t, sq, c, w)
    for z, m, r in of.params():
        a2 = of.up(m / 2 + t * m * m * comp)
        a4 = of.up(r * b + t * 8 * r * m * (cross * pp.root(d) + comp * b))
        a6 = of.up(16 * t * upper * r * r * d)
        val.append((z, a2, a4, a6))
    return H, tuple(val)


original = rp.price


@cache
def price(t, q, g, n, Y, k, b, d, contrast, tail):
    if not n:
        _tr, sq, c, w = limits(g, n, tail)
        s = F(".566") * t
        f = pp.root(F(sq, 2))
        assert s * f < 1 and t * q * Y < 240
        cross, comp, _ = coeff(t, sq, c, w)
        slope = 1 + s * (comp + F("1.9"))
        ratio0 = F(1, 6) * pp.root(d) * 1024
        newtest = s * contrast * (slope + s * cross * ratio0)
        oldtest = s * contrast * (slope + s * pp.root(w) / (1 - s * f) * ratio0)
        assert oldtest >= 1 or newtest < 1, (float(oldtest), float(newtest))
    return original(t, q, g, n, Y, k, b, d, contrast, tail)


def check():
    scalar()
    rp.parameters()
    rp.constants()
    old = rp.P.steps
    try:
        rp.price = price
        of.envelope = polynomial
        of.angular.cache_clear()
        original.cache_clear()
        price.cache_clear()
        with rp.settings():
            rp.C.Jbound = rp.J
            clips = rp.screens()
            rare, common, tail = rp.calculation()
            out = (
                rp.P.m.outside()
                + clips
                + sum(
                    F(1, 2**d)
                    for d in (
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
                v = out + (term + tail) * rp.P.upper(F(".151"))
                print(exponent, float(v * rp.P.upper(F(exponent))))
                assert v * rp.P.upper(F(exponent)) < 1
                assert 2 * v * 2**bits < 1
    finally:
        rp.P.steps = old
        rp.price = original
        of.envelope = old_envelope
        of.angular.cache_clear()
        original.cache_clear()
        price.cache_clear()


old_envelope = of.envelope

if __name__ == "__main__":
    check()
