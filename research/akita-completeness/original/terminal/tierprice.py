from collections import Counter
from fractions import Fraction as F
from math import log

from radial import C, N, Q, V, bigexp, check_bin, exp_upper, explow, propose, tail

from terminal import p

assert __debug__

DELTA = F(".19")
CUTOFF = 25033103
LIMIT = 28000000
VAR = F(".14")
SIGMA = 2315000
STEPS = tuple(range(40, 103, 2))


def admission():
    j, d = F("3.9"), DELTA
    c = (3 * j**2 - F("16.5") - (1 + j**2) * d * (2 * j - d)) / (
        F("4.849") * j**2 * (j - d) ** 2
    )
    u = F("1.021")
    H = 7 * 224 * 16**2 + 224
    x = ((u**32 + u**-32) / 2 - 1) / (32**2 * 8 * 128)
    range_cost = (
        128
        * F(".7115") ** -8
        * (u**-2016 + u**-2081)
        * (256 + ((1 + x * H) ** 248 - 1) * LIMIT / H)
    )
    assert range_cost < F(".000265")
    assert F(".9927") * (c - range_cost) > F(1, 200)
    assert CUTOFF * 31 <= 776026197
    assert CUTOFF - 11595063 - 12 * 224 * (6 * 16**2 + 4) - 41664 >= 9250000


def tilt(j):
    return F(9 * j, 10**7)


def projections(maximum=None):
    x = 2 * tilt(max(STEPS) if maximum is None else maximum)
    a = F(bigexp(256 * x), Q)
    g = [F(2 * k + 1, 2) for k in range(-16, 16)]
    assert 81 * a <= sum(i * i for i in g) / 32 <= 90 / a
    assert (a - 1) * sum(abs(i) for i in g) / 32 <= F(".4")
    assert a * sum(i**4 for i in g) / 32 <= F("11") ** 4
    assert F("11.4") ** 4 <= 3 * 90**2
    t = F(bigexp(4 * x), Q)
    assert F("1.25") / t >= F("1.24")
    assert F(".5") + t - 1 <= F(".502")
    assert F(".82") * 81 >= 66
    assert F("1.24") >= (1 / F(".18") - 1) * F(".502") ** 2
    assert F("1.03") * 90 <= 95
    assert 4 + (1 + 1 / F(".03")) * F(".502") ** 2 <= 95
    assert 170 > F("2.502") ** 2 and (170 - F("2.502") ** 2) ** 2 >= 3 * 90**2


def variance():
    d = 128
    w = F(31, d)
    b = 4 * w * w * d
    beta = F(".071")
    assert min(2 * w * w, F(".628") * 2 * w * 30 / 127) >= beta
    h = 11270000
    assert beta * h * h >= 3000000**2
    low = Counter((1108 + 7 * j + i) % 256 for j in range(96) for i in range(6))
    assert Counter(low.values()) == {1: 28, 2: 136, 3: 92}
    z = 9250000
    cap = 4 * 224 * 16**2
    m = b * 66 * 224 * (2 * z - 28 * cap)
    assert m >= SIGMA**2
    a = 6 * (2 * b * 95) ** 2 * (128 * z * z + h * h) / m**2
    r = 170**2 * b * b * 4 * 7 * cap * 3 * 224 * z / m**2
    s = 4 * 2 * b * 95 * (z + h) / m
    assert a + r < VAR and s < 2 * VAR and r * s <= (VAR - a - r) * (2 * VAR - s)
    print("variance terms", *(round(float(i), 7) for i in (a, r, s)))


def binary(s):
    assert 192 * (32 + 2 * 96) // 2 == 21504 and 192 * (32 + 4 * 96) == 192 * 416
    return exp_upper(s * (21504 - 41664) + s * s * 192 * 416 / 8 + F(768 * 99, p))


def shape(s):
    x = s * DELTA * SIGMA / 31
    assert VAR * (1 + x / 2) < 1
    return (
        VAR + (1 - VAR * (1 + x / 2)) * exp_upper(-x) + exp_upper(s * (CUTOFF - LIMIT))
    )


def cost(use_shape):
    price = {j: binary(tilt(j)) * (shape(tilt(j)) if use_shape else 1) for j in STEPS}
    logs = {j: log(float(price[j])) for j in STEPS}
    value = tail() + 41 * exp_upper(V * (192 - (N + 1) * C))
    for i in range(840):
        lo, hi = F(i, 2), F(i + 1, 2)
        j = min(STEPS, key=lambda k: propose(float(lo + hi) / 2, k) + logs[k])
        value += check_bin(lo, hi, j) * price[j]
    return value


def verify():
    admission()
    projections()
    variance()
    assert 40 * bigexp(F(((300 + 96) * 128 + 1536) * 99, p)) < 41 * Q
    budget = F(1, 2**130)
    error = F(Q, explow(94))
    for use_shape, k in ((False, F("9.89")), (True, F("10.7"))):
        v = cost(use_shape)
        left = budget - error - (F(1, 2**138) if use_shape else 0)
        print(
            "shape",
            use_shape,
            "log integral",
            log(float(v)),
            "ceiling",
            log(float(left / v)),
        )
        assert v * bigexp(k) < Q * left
        assert F(bigexp(k), explow(F("98.44"))) + error < F(1, 2**108)
    assert F(Q, explow(96)) + 5 * F(Q, explow(94)) < F(1, 2**133)
    assert 5 * F(Q, explow(93)) < F(5, 2**134)


if __name__ == "__main__":
    verify()
