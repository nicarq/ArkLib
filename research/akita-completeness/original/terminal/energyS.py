from fractions import Fraction as F
from functools import cache
from math import ceil, log

import phasegrid
from law import exp
from projection import DEN, levels, lg, moment

assert __debug__
R = 10**80
V = F(21, 80)
trace = 62000000
cap = 17000**2
tau = F(3, 20)
h = F(85, 4)
d = 11 * 31
G = F(".993612")
L = h * 11 * 12152 / 65536
D = h * 4 * 11 * 31**2 / 65536


def rnd(x, a=10**12):
    return F(ceil(x * a), a)


def pos(x):
    return rnd(exp(x, True) if x >= 0 else 1 / exp(-x, False), R)


def roundlog(x):
    a = F(ceil(log(float(x)) * 1000), 1000)
    assert x < exp(a, False)
    return a


def check():
    assert F(".138") + F(".000000057") * 682 * (2 * 11 * 31**2 - 682) < 1
    assert D < 14 and L < 44
    assert 2 * F(".1612") * G**464 + F("1.806") * G**1364 < F(".02")
    assert 224 * F(".532") ** 2 < 64 and 224 * F(".52") ** 2 < 64
    err = 2 * F(".1612") * 682 * h * F(44, 7) * G**460 / 256**2
    err += F(".004") * 682 * 4 * G**460 / 256 + F("1.806") * 682 * 4 * G**1356 / 256
    s = F(17, 512)
    e2 = F(1, 12) + F(".102") * G**464 + F(".17") * G**1364 + s * s + 2 * s * F(".02")
    assert L + 224 * (2 * err + e2) < 77
    u = F(d, 4 * 218)
    assert 2 * 224 * F("13.214") * ((1 - u) * G**682 + u * G**464) < 164
    assert 112 * 224 * G**1364 < F("4.011")
    assert F(17000, 256) < 67
    assert F(2**32, 2**32 - 99) ** (110 * 2048) < F("1.01")


@cache
def lines():
    result = []
    for grade in levels():
        for m, q, mu, B in [
            (1, 1, 57, 1440000),
            (63, 1, 17, 1440000),
            (16, 4, 57, 1485000),
        ]:
            factor = F(9, 5) if q == 1 else F(9, 8)
            batch = []
            for c in range(20000, 130001, 2000):
                if c <= 4760 * grade[1] + mu**2:
                    continue
                batch.append(
                    (F(moment(c, q, mu, *grade), DEN) + F(B, c), 1 / (c * factor))
                )
            result.append((m, batch))
    return result


@cache
def tail(x):
    v = 0
    for m, batch in lines():
        a = min(u - b * x for u, b in batch)
        if a >= 0:
            return F(1)
        v += m * pos(a)
    return min(F(1), rnd(F("1.05") * F("1.01") ** 6 * v + F(1, 2**160), R))


def clip(r, x):
    u = min(r, (1 - V * trace / cap) / (2 * V * x))
    assert 0 <= u and 2 * u * V * x < 1
    return pos((r - u) * cap + F(trace, 2 * x) * lg(1 / (1 - 2 * u * V * x)))


def pairs(r):
    value = 0
    prev = 1
    for x in range(3000000, 16750001, 250000):
        now = tail(x)
        assert now <= prev
        value += (prev - now) * clip(r, x)
        prev = now
    value += prev * pos(r * cap)
    return roundlog(value)


def phase(s):
    b = phasegrid.b
    try:
        phasegrid.b = F(1, 4)
        return roundlog(
            phasegrid.price(4, s * 1024 * 164 / tau)
            * F("1.05")
            * F("1.01")
            * F("1.000000005")
        )
    finally:
        phasegrid.b = b


def base(s):
    W = s / F(".55")
    z = 2 * s / F(".45")
    u = W * 19040
    low = F("9636.011") + 990000 * W * (pos(u) - 1 - u) / u**2
    assert 4 * z * D < 1
    logprice = z * 128 + z * 2 * L * (1 + z * 2 * D / (1 - 4 * z * D))
    correction = (pos(logprice) - 1 - z * (128 + 2 * L)) / z
    high = 77 + correction + 224 * F(".054") ** 2 / F(".04")
    y = 4 * z * 8 * 67
    coeff = F("1.04") + 4 * z * (D + 4 * (pos(y) - 1 - y) / y**2)
    return rnd(low + high), rnd(s * 512 * coeff / 65536 / (1 - tau), 10**16)


if __name__ == "__main__":
    check()
    for a, allow in zip(
        [7, 10, 14, 18, 21, 24, 27, 30, 33, 36],
        [1158, 1755, 2679, 3781, 4752, 5875, 7189, 8756, 10676, 13155],
        strict=True,
    ):
        s = F(a, 10**6)
        u, r = base(s)
        v = pairs(r)
        t = phase(s)
        cost = s * (1024 * u - 10**7) + tau * t + (1 - tau) * v + F(".02")
        assert cost < F(allow, 1000)
        assert F("1.01") ** 2 < exp(F(".02"), False)
        print(
            a,
            float(u),
            float(r),
            float(v),
            float(t),
            float(cost),
            float(cost * 7 / a),
            flush=True,
        )
