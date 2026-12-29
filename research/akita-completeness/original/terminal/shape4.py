from collections import Counter
from math import comb

from dualcert import adj, rate, rise
from projection import DEN, levels, moment
from rayproof import price
from smooth4 import check
from tilted4 import F, Q, bigexp, ceil, explow, log

assert __debug__


def charge_lambda():
    total = 0
    for grade in levels():
        for m, q, mu, fixed in [
            (1, 1, 57, 1440000),
            (63, 1, 17, 1440000),
            (16, 4, 57, 1485000),
        ]:
            l = F(9, 5) if q == 1 else F(9, 8)
            score = max(
                (6000000 / l - fixed) / c - F(moment(c, q, mu, *grade), DEN)
                for c in range(20000, 130001, 2000)
                if c > 4760 * grade[1] + mu**2
            )
            assert score > 0
            total += F(m * Q, explow(score))
    assert total * bigexp(F(39)) < Q
    print("spectrum log", log(float(total)), flush=True)


def centered():
    rho = F(comb(128, 31), 2**98)
    c = F(21, 4)
    assert 128 * rho**11 * ((3 + c) / 4) ** 341 * bigexp(F(100)) < Q * c**219
    d = 341
    G = F(".993612")
    chord = G ** (2 * d) * (1 - F(d, 4 * 218)) + G ** (2 * d - 218) * F(d, 4 * 218)
    assert 2 * 224 * F("13.214") * chord + 112 * 224 * G ** (4 * d) < 168
    assert 9632 + 168 == 9800


def up(x):
    return F(ceil(10**7 * x), 10**7)


def energy(s, one):
    if one:
        assert 0 < s <= F(2, 10**5)
        return s * (5100000 + 1024 * 224 * F(43, 2)) + 1024 * 416 * s * s * 514
    assert 0 < s <= F(1, 10**5)
    b = F(85, 4) * 4 * 11 * 31**2
    c = 1 / (1 - 4 * s * b / 42325)
    r = s * 512 * c / 42325
    low = (
        1024 * s * 9800
        + 512 * 990000 * (F(bigexp(2 * s * 19040), Q) - 1 - 2 * s * 19040) / 19040**2
    )
    high = s * 1024 * (224 * 27925 + c * 11 * 12152 * F(85, 4)) / 42325
    w = up(2 * r * F(21, 80) * 6000000)
    norm = F(31, 6) * (w + rise(w))
    assert 37 > r * 17000**2
    norm += F(Q, explow(37 - r * 17000**2))
    norm += F(Q, explow(100 - r * 17000**2 - s * 100 * 1024))
    return up(low + high + norm)


def run(whole, one):
    f = 7 if one else 5
    norm = 47
    lam = 24
    a, m = F(".27"), F(".2391")
    p = a / (1 + a)
    beta, T = m + F(2, 1230), F(".13")
    opt = []
    now = adj(a)
    assert F("29.934") ** 2 >= 896
    for j in range(40, 121, 10):
        t, L = rate(j, whole)
        t = F(ceil(t * 10**6), 10**6)
        L -= F(603, 10**6)
        w = 2 * t * F(".283") * f
        assert w + 2 * beta * t * f < 1 and 2 * t * f <= 2
        q = (p + F(2, 1230)) * t
        b = up(
            (p * (1 - 3 * p) / 2 + (m - p) ** 2) * t**2
            + rise(w) / (2 * f * f)
            + q * F("29.934") / (2 * norm)
        )
        cost = (
            now
            + q * (F("29.934") * norm / 2 + 47 + 2 * f)
            - L
            - 324 * t
            + b * (625 - F("2.8") * 1152 - 768 * F("1.4") ** 2)
        )
        s = b * F("2.8") * 224 / 10**6
        fac = 1 / (1 + 2 * beta * lam * (T - t))
        for i in range(2, 9):
            h = F(i, 10)
            if s / h > F(2 if one else 1, 10**5):
                continue
            opt.append(
                (
                    cost + h * energy(s / h, one),
                    1 - 2 * beta * T * lam * fac,
                    2 * beta * T * fac**2,
                    1 - h,
                )
            )
    total = 0
    radii = Counter(
        2 * (i * i + j * j)
        for i in range(-15, 16)
        for j in range(-15, 16)
        if 2 * (i * i + j * j) <= 420
    )
    for r, count in radii.items():
        best = 100
        for cost, slope, z, h in opt:
            theta = r * z
            v = cost - r * slope
            candidates = [
                F(ceil(10000 * x), 10000)
                for x in (v - 2 * theta, v + h * price(theta / h))
            ]
            if max(candidates) >= 0:
                continue
            best = min(best, sum(F(Q, explow(-x)) for x in candidates))
        assert best < 1
        total += count * best
    total *= F(200, 314) * F(bigexp(F(".031")), Q)
    print("main", whole, one, log(float(total)), flush=True)
    law = F("1.01") ** 2 if one else F("1.05") * F("1.01") ** 6
    total = (
        law * (total + 41 * F(Q, explow(120)))
        + 41 * 64 * F(Q, explow(F(".26") * 420))
        + F(Q, explow(94))
    )
    print("total", whole, one, log(float(total)), flush=True)
    assert total * bigexp(F("93.53") if one else F("92.11")) < Q


if __name__ == "__main__":
    check()
    charge_lambda()
    centered()
    for whole in [1, 2]:
        run(whole, False)
        run(whole, True)
