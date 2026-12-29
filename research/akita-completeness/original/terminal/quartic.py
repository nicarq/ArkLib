import sys
from pathlib import Path

sys.path.extend(
    str(Path(__file__).resolve().parents[1] / d) for d in ("l3", "universal")
)
from fractions import Fraction as F
from functools import cache
from math import ceil, log

import fewangle as a
import noM as N
import pairedshape as P
import plainprice as pp
from dualcert import Q, explow
from projection import lg
from signtier import root, upper

assert __debug__
e = F(2, 123) * F(".63") * F(".08")


def bessel():
    a = F(".63")
    v = a * a / (2 * a - 1)
    assert (4 + a) ** 2 < 24 and (a - v) * (8 + v * v) + 4 * v * v > 0
    assert upper(F("2.8")) + upper(F("-2.8")) < 18
    for j in range(28, 40):
        x = F(j, 10)
        assert (15 + upper(x + F(".1"))) * upper(-F(".08") * x * x) < 32
    assert 15 * upper(F(-4)) + 1 < F("1.28")
    assert F(".04") * upper(F("3.125")) < 1


profiles = (
    tuple(map(F, ("23.6", "150", "3.8", "1.5", ".1", ".15", "-8", "22", "1.4"))),
    tuple(map(F, ("25", "1100", "5.8", "2", ".1", ".18", "-5", "185", "1.9"))),
)


def up(x):
    return F(ceil(x * 10**7), 10**7)


@cache
def charge(h, y):
    l = h * (1 - y + y * y / 2 - y**3 / 6)
    assert 0 < l <= h <= F(1, 3)
    pin = 126 * h / (123 * (1 + l) ** 3)
    assert pin <= h
    w = F(int(126 * l / (1 + l) ** 2 * 10**6), 10**6)
    term = val = F(1)
    for i in range(1, 80):
        term *= w * w / (4 * i * i)
        val += term
    assert w * w < 2 * 80 * 80
    v = (val + term) * Q / explow(w) * h ** (-31) * (1 + h) ** 126 * (1 + pin) / 2**98
    z = up(F(log(float(v)))) + F(1, 10**6)
    assert v * Q <= explow(z) and z >= 0
    return z, pin


def geometry(i, s):
    _, w, f, d, rho, _al, _save, q, v = profiles[i]
    S = s + e
    D = d + rho
    c = rho + D * (root(e / S) + e / S)
    b = f + c
    W = w + 2 * e / S * 1536 * D**2
    T = 1536 * e * D / S
    ell = rho + 2 * e * D / S + F(".02")
    hp = c + (F(".14") if i == 0 else F(".20"))
    qr = q + 2 * e / S * (128 * D**2 + 256 * D * rho)
    return [up(x) for x in (b, W, T, ell, hp, qr, v + c)]


@cache
def line(i, t, h):
    _lam, _w, _f, d, _rho, _al, save, _q, _v = profiles[i]
    s = F(9, 32)
    S = s + e
    b, W, T, ell, hp, _, _ = geometry(i, s)
    x = 2 * S * t
    r0 = 1 - x * b
    assert r0 > 0
    heat = t * S * T + W * (lg(1 / r0) - x * b) / (2 * b * b)
    z, _pin = charge(h, t * d)
    p = h / (1 + h)
    H = 1 / (4 * (1 - h * h))
    k = (H + p) / 2
    r = root(S / s * ((H - p) ** 2 / 4 + F(".032") * k * k) + S * e * (1 - k / s) ** 2)
    kk = k * S / s
    cost = kk * kk * ell + 2 * kk * r * hp + b * r * r + x * (kk * hp + b * r) ** 2 / r0
    return (
        up(t * save + heat + 12 * z),
        up((p + e) / 2 + t * cost),
        p * (1 - 3 * p) / 24 * P.K,
    )


def price(i, y, h, x, t):
    c, b, d = line(i, t, h)
    return c + b * x + d * x * x


@cache
def common(i, t):
    old = a.price, a.penalty
    a.price = price
    a.penalty = lambda h, x: F(".015") * x * h / (4 * (1 + h))
    a.ends.cache_clear()
    try:
        return a.cost(i, profiles[i][0], t)
    finally:
        a.price, a.penalty = old
        a.ends.cache_clear()


@cache
def marked(i, t, n, g):
    lam, _w, _f, d, rho, al, save, _q, _v = profiles[i]
    s = F(".261")
    S = s + e
    b, W, T, ell, hp, qr, vv = geometry(i, F(".231"))
    x = 2 * S * t
    r0 = 1 - x * b
    eta = g / (1 - g)
    assert r0 > 0
    k = eta * min(x * b / r0, x * vv + x * x * b * b / r0 if n == 1 else x * b / r0)
    assert 0 < k < 1
    tr = eta * n * (x * 128 * e * (d + rho) / S + x * x * qr / r0)
    extra = tr + (lg(1 / (1 - k)) - k) * eta**2 * x * x * n * qr / (k * r0) ** 2
    heat = x * T / 2 + W * (lg(1 / r0) - x * b) / (2 * b * b) + extra / 2
    B = (
        1
        + x * ell
        + (x * hp) ** 2 / r0
        + eta * (root(n * al) + x * hp / r0) ** 2 / (1 - k)
    )
    rates = []
    for j in range(250, 325, 5):
        h = F(j, 1000)
        c = F(4 * j + 1310, 10000)
        assert c <= s
        z = (12 - n) * charge(h, t * d)[0] + (1 - g) * n * charge(h, t * d / (1 - g))[0]
        rates.append((up((c + e) * B), up(z)))
    old = pp.rates, pp.Y
    pp.rates, pp.Y = rates, 51
    try:
        return t * save + heat + pp.leading(t, lam)
    finally:
        pp.rates, pp.Y = old


def fallback():
    weights = [F(5, 8)] * 6 + [F("1.05")] + [F(1)] * 4 + [F(".53")]
    norm = sum(x * x for x in weights)
    prob = [x * x / norm for x in weights]
    assert max(prob) < F(".15") and max(prob) / 64 < P.peak
    assert F(3, 256) * sum(p * p for p in prob) < P.K
    assert F(".015") < F(1, 64) and F(1, 32) < P.ord2
    shift = F(".03")
    assert -31 * shift * (12 - F(1, 64)) < -8
    assert 1534 * shift**2 < 150 and 128 * shift**2 < 22
    assert 767 * shift**4 < F("3.6") ** 4 and 64 * shift**4 < F("1.4") ** 4


def check():
    total = (
        P.m.outside() + 160 * P.upper(-108) + F(1, 2**171) + F(1, 2**136) + F(1, 2**140)
    )
    for high in (True, False):
        for i in range(1, 9) if high else range(1, 11):
            value = P.price(i, high, F("8.48"), N.allocation)[0]
            fee = max(
                F(ceil(N.change(i, high, a) * 10**6), 10**6) for a in (False, True)
            )
            opening = F("-30.91") if high else F(N.targets[i], 1000)
            total += value * P.upper(opening) * P.upper(fee + F(1, 10**6))
    print(-log(float(total)), flush=True)
    assert total * P.upper(F("91.14")) < 1 and total * 2**130 < 1


if __name__ == "__main__":
    P.common, P.marked = common, marked
    P.price.cache_clear()
    P.verify()
    pp.scalar()
    bessel()
    fallback()
    check()
