import sys
from pathlib import Path

sys.path.extend(
    str(Path(__file__).resolve().parents[1] / d) for d in ("l3", "universal")
)
from fractions import Fraction as F
from functools import cache
from math import ceil, log

import noM as N
import pairedshape as P
import plainprice as pp
import quartic as q
from certificate import P as scale
from certificate import cos_range
from tworow import bigexp

from terminal import Q, explow

assert __debug__
mu = F(".1755")
d = mu / 64
bound = 805
Jbound = 714


def proof():
    delta = F(".19")
    j = F("3.9")
    prob = (3 * j * j - F("16.5") - (1 + j * j) * delta * (2 * j - delta)) / (
        F("4.849") * j * j * (j - delta) ** 2
    )
    assert F(".9927") * (prob - F(".000265")) >= F(1, 200)
    p = F(31, 128)
    v = F(".628") * 2 * p * F(30, 127)
    w = 2 * p * p
    assert (31 * d / (1 - d / 4) / delta) ** 2 * (1 / (4 * v) + 3 / (4 * w)) < 2
    g = [[] for i in range(128)]
    for i in range(128):
        t = 4 * (i % 16)
        j = i // 16 % 4
        if j == 0:
            g[t + i // 64 * 64].append(i)
        elif i < 64:
            g[t + j].append(i)
            g[t + 68 - j].append(i)
        else:
            g[t + 64 + j].append(i)
            g[t + 4 - j].append(i + 128)
    for i, b in enumerate(g):
        assert len(b) == 1 + (i % 4 != 0)
        total = 0
        for c in g:
            intervals = [cos_range(4 * (x - y)) for x in b for y in c]
            total += max(abs(sum(r)) for r in zip(*intervals))
        assert total <= scale * 64 * len(b) * F("1.48")
    assert 528 + mu * (528 + 17 * 31) < Jbound
    assert 528 + mu * F("1.48") * (528 + 17 * 31) <= bound
    p = F(100, 10**6) * F(271, 270) / 1024
    diff = F(".065") - 2 * p * 124 * bound
    assert diff > 0 and 2 * 496 * 128 * 1000 * Q < explow(diff**2 / (4 * p * 248))
    amp = 5952 + bound - 528
    assert 114688 * (6 * amp * 37 * F(".655") ** 31 + F(1, 4)) < 400000
    B = 224 * Jbound * F(31, 2)
    J = 224 * amp * 96
    y = F(2 * 90, 10**5 * 1024)
    assert 1 + y * J + F(bigexp(y * B), Q) * (J / B) ** 2 < 2**20
    assert mu < 1 and d * 64 < 1
    assert 25033103 * 31 <= 776026197


@cache
def raw(step, k, n):
    assert n == 1 and 0 < step <= 100
    u = F(step, 10**6)
    phi = F(9, 10) * u / 1024
    p = phi * F(271, 270)
    B = F(31, 2) * Jbound * 224
    y = 20 * phi
    j = k * (F(bigexp(y * B), Q) - 1 - y * B) / (10 * B**2)
    w = p * F(85, 4) * 4 * 31**2 / F(9, 10)
    assert 2 * w < 1
    t = p / (1 - 2 * w) + j
    assert (1 - mu) ** 2 + phi / t * (mu - mu**2) <= 1 - mu
    return t, p * (1 + w / (1 - 2 * w)) + j


ordinary = (0, 21, 18, 16, 13, 11, 13, 10, 11, 13, 11)
higher = (0, 32, 29, 26, 23, 20, 18, 15, F("3.5"))


def public_cost(i, high):
    step = 60 if high else P.steps[i]
    s = F(9 * step, 10**7)
    dmin = min(7, i if i < 9 else i - 3)
    t = F(ceil(raw(step, P.m.maxj[dmin], 1)[0] * 10**13), 10**7)
    assert t < P.theta and s * P.theta / t < F(".000098304")
    value = P.price(i, high, F("7.03"), N.allocation)[0]
    fee = max(N.change(i, high, b) for b in (True, False))
    opening = F("-30.91") if high else F(N.targets[i], 1000)
    gain = s * d / 4 * (25033103 - 96 * 115248)
    return value, q.up(fee + opening + F(1, 10**6)), gain


def check():
    P.verify()
    pp.scalar()
    q.fallback()
    outside = (
        P.m.outside()
        + 40 * P.upper(-108)
        + sum(F(1, 2**j) for j in (171, 136, 140, 145, 200))
    )
    rare = other = outside
    extra = F(0)
    for high, fees in [(False, ordinary), (True, higher)]:
        for i, b in enumerate(fees[1:], 1):
            value, price, gain = public_cost(i, high)
            x = value * P.upper(price + b + gain)
            y = value * P.upper(price + b + 15)
            rare += x
            other += y
            extra += y * P.upper(-F(54, 10**6) * (28000000 - 25033103))
            print(high, i, -log(float(x)), -log(float(y)), flush=True)
    rare += extra
    print("tier prices", -log(float(rare)), -log(float(other)), flush=True)
    assert rare * 2**130 < 1 and other * 2**108 < 1
    assert rare * P.upper(F("91.18")) < 1 and other * P.upper(F("76.97")) < 1


def verify():
    proof()
    old = P.common, P.marked, P.m.raw
    P.price.cache_clear()
    try:
        P.common = lambda i, t: F(0)
        P.marked = lambda i, t, n, g: F(0)
        P.m.raw = raw
        check()
    finally:
        P.common, P.marked, P.m.raw = old
        P.price.cache_clear()


if __name__ == "__main__":
    verify()
