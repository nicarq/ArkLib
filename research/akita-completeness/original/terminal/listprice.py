from math import ceil, comb
from pathlib import Path

import bias
import law
from cert5 import fallbackrate, rate, small
from kernel5 import density5
from law import F, Q, p
from powers5 import fit, shiftpoly
from rare5 import tailfn
from tail3 import Q as scale
from tail3 import bigexp

from terminal import explow

assert __debug__
B = F(4096, 100)
S = 28000
BASE = F(3423, 2)


def frequencies(m, A, W):
    d = [1] + [0] * 11
    powers = []
    for n in range(m + 1):
        h = sum(v * (2 * i + 1) * F(W, 8 * A) ** i for i, v in enumerate(d))
        powers.append((F(1, 2**190) + h / Q) * F(896 * A, S) ** n)
        e = [F(0)] * 12
        for i, v in enumerate(d):
            if i == 11:
                e[11] += v
            else:
                a = F(1, 4) + F(i, 56)
                e[i] += a * v
                e[i + 1] += (1 - a) * v
        assert sum(e) == 1
        d = e
    return powers


def law_grid(high, m):
    hist = [
        tuple(map(int, line.split()))
        for line in Path("listbins.hist").read_text().splitlines()
    ]
    weights = [(r[0], r[1 + int(high)]) for r in hist]
    assert sum(n for i, n in weights) == p
    assert all(0 <= i < 6000 * 16 and n >= 0 for i, n in weights)
    u = round(F(sum(n * i for i, n in weights), p))
    v = [sum(n * (i - u) ** j for i, n in weights) for j in range(m + 1)]
    assert abs(F(v[1], 16 * p)) + F(7, 100) < F(1, 5)
    assert F(v[2], 256 * p) < 759**2
    z = bias.conv(
        bias.power(v, 128), bias.power([x * 2**i for i, x in enumerate(v)], 384)
    )
    return F(u, 16), [F(t, p**512 * (16 * S) ** i) for i, t in enumerate(z)]


def design(high):
    m, A, W, x = (34, 4090, 235, 1900000) if high else (22, 13000, 760, 1780000)
    nu, v = law_grid(high, m)
    poly = fit(v, m // 2)
    mu = nu + 4
    assert min(shiftpoly(poly, F(x - 896 * mu, S))) > 0
    error = bias.dots([abs(t) for t in bias.mul(poly, poly)], frequencies(m, A, W))
    norm = 0
    for j in range(len(poly)):
        y = [comb(i, j) * t for i, t in enumerate(poly) if i >= j]
        entry = bias.dots(bias.mul(y, y), v)
        norm += law.sqrt_up(entry) * F(7 * 896, 100 * S) ** j
    top = F(ceil((norm**2 + error) * 10**32), 10**32)
    print(
        "design",
        m,
        "base",
        float(nu),
        "independent",
        float(norm**2),
        "error",
        float(error),
        flush=True,
    )

    def tail(t):
        assert t >= x
        z = F(t - 896 * mu, S)
        return F(top, sum(v * z**i for i, v in enumerate(poly)) ** 2)

    return tail


def rare():
    density5()
    cost = 6900
    assert B * 50 * 67 / 20 < cost
    big = 44 * comb(24, 11)
    small_count = 32 * 3 + 8 * 4 + 1
    failure = cost * big * 2 * (3 * F(1, 32 ** (4 * 20)) + 8 * F(1, 32 ** (4 * 8)))
    failure += cost * small_count * 16 * 2 * F(1, 32 ** (4 * 2))
    failure += cost * small_count * 48 * 2 * F(1, 32 ** (4 * 12))
    atom = F(189, 1024)
    failure += cost * 48 * 2 * (atom**38 + 38 * atom**37)
    failure += cost * 12 * 2 * F(1, 32 ** (4 * 24))
    excess = 3 * cost * 2 * (atom**8 + 8 * atom**7)
    assert excess < 3
    a, b, c, z, w = map(tailfn, (4, 8, 16, 32, 128))

    def primary(x):
        d = x - 896 * BASE
        many = w(896 * (BASE + F(3 * d, 5 * 672))) + c(896 * (BASE + F(2 * d, 5 * 224)))
        kept = F(x - 224 * 1708, 896 - F(224, 3))
        few = b(896 * kept) if kept > BASE else 1
        allbad = F(x - 224 * 5124, 672)
        worst = b(896 * allbad) if allbad > BASE else 1
        return (big * many + small_count * few + excess * worst + a(x)) / Q

    def fallback(x):
        avg = F(x - 224 * 5124, 672)
        return (z(896 * avg) if avg > BASE else F(1)) / Q

    return failure / Q, primary, fallback


def integrate(tails, rate_fn):
    accum = [0] * len(tails)
    last = F(0)
    for x in range(1780000, 3400000, 2000):
        r = rate_fn(x + 2000)
        lim = min(1 / B, F(scale, explow(r))) if r else 1 / B
        assert lim >= last
        for j, fn in enumerate(tails):
            accum[j] += F(ceil((lim - last) * fn(x) * 10**92), 10**92)
        last = lim
        if lim == 1 / B:
            break
    assert last == 1 / B
    return accum


if __name__ == "__main__":
    mid = design(False)
    high = design(True)
    f, a, b = rare()
    t = integrate([a, lambda x: min(mid(x), high(x)) if x >= 1900000 else mid(x)], rate)
    v = integrate([b], fallbackrate)
    costs = [small(), f / B] + t + v
    print("in units of 40.96 exp(-96)", [float(k * bigexp(96) / scale) for k in costs])
    assert sum(costs) * bigexp(96) < F(2) * scale
    assert 2 * B * scale * 2**134 < 5 * explow(F(96))
