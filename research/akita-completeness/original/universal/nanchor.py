from fractions import Fraction as F
from math import ceil

from ncurve import clean
from nfixed import energy, energyT
from nfixed import energy as eng
from nfixedcp import D, cache, choices
from nfixedcp import geometry as base
from nquart import LN, A, cl, cuts, exp, gg, grid, limit, log

knots = (11500, *range(12000, 26000, 1000))
assert __debug__


def geo(k, R, side):
    key, count = base(k)
    m, f, n, _z, r, h = key
    a = R - 1
    mu = 10
    binary = det = scaled = partial = 0
    if 23 in side:
        f += a
        if k < 64:
            f += a
        elif k < 192:
            f += R
            n -= 1
        else:
            mu += 1
    if 29 in side:
        if k < 192:
            mu += 1
        elif k < 224:
            det += 1
        elif k < 432:
            scaled = R
            n -= 1
            if k >= 416:
                count -= 1
        else:
            binary += 1
        if k < 240 or 256 <= k < 320:
            binary += 1
        if 240 <= k < 256 or 320 <= k < 328:
            assert h == 1
            h = 0
            partial = R
    assert n >= h + r - 4 >= 0 and count >= 0 and m in (0, 4)
    return ((m, f, n, r, h, scaled, partial), count, a * mu, a * binary, a * det)


@cache
def elines(f, r, partial):
    out = []
    for j, (v, w) in enumerate(energyT()):
        s = D(50 + 25 * (j // 5)) / 10**6
        extra = energy(s, f) - energy(s, 18) + D("1e-14")
        if r:
            extra += eng(s, r)
        if partial:
            extra += eng(s, partial) + s * 2560 * partial
        out.append((v + extra / s, w))
    return out


@cache
def en(f, r, partial, n):
    c = cuts((8, 5))[0]
    p = D(max(0, (n - 13000) // 330)) * LN
    v, w = min(elines(f, r, partial), key=lambda z: z[0] + z[1] * (p + c))
    return v + w * c, w


@cache
def rem(c, r, q):
    return min(
        gg(t, 60, 1, q) + D(430**2 * r) / (c - t * r) for t in range(5000, c // r, 3000)
    )


@cache
def tangents():
    out = []
    for i in range(22):
        h = F(i, 80)
        z = F(0)
        price = F(0)
        for a in (F(1, 2), 1, 2, 4):
            x = min(F(19, 20), h * a)
            y = x * x
            m = sum(y ** (j - 1) / F(2 * j - 1) for j in range(1, 11))
            b = y * m / 2 - sum(y**j / F(2 * j * (2 * j - 1)) for j in range(1, 11))
            z += a * a / m
            price += 128 * b
        out.append((ceil(224 * z), D(price.numerator) / price.denominator))
    return out


@cache
def strip(c, m, n, q):
    return min(
        p
        + log(D(c) / (c - v * n))
        + (3 * log(D(q * c) / (q * c - v * n)) if q else 0)
        + D(n * m * m) / (c - v * n)
        for v, p in tangents()
        if c > v * n
    )


J = 112000


@cache
def locharge(u):
    return (102296 * J * u) // (J * u + 102296 * (8 - u))


@cache
def weighted(c, mode, V, q, u):
    def row(t):
        tmp = (t - V) * J * u
        alpha = max(0, 102296 * (J * u - (8 - u) * (t - V)))
        assert alpha < tmp
        return (
            (
                log(D(t) / (t - V))
                + 15 * log(D(t) / (t - 1592))
                + (48 * log(D(q * t) / (q * t - 1592)) if q else 0)
            )
            / 2
            + D(15410 if mode else 2291) / (c - t)
            + log(D(tmp) / (tmp - alpha)) / 2
            + log(D("108.8")) * (8 - u) / u
        )

    return min(row(t) for t in range(V + locharge(u) + 1, c, 1000))


@cache
def fn(c, m, q, k, charge, u):
    mode, f, n, _, _, s, p = k
    v = D(0)
    for g, V in ((2, 4248), (4, 6904)):
        y = strip(c, m, f, q) + D(11 * m * m) / c + weighted(c, mode, V, q, u)
        if q == 0:
            y += clean(c, g, m, mode, n, False)
            if s:
                y += grid(c, m + 1, s)
        else:
            y += cl(c, g, m, q, mode, n, False, charge)
            if s:
                y += gg(c, m + 2, s, q)
        if g == 4:
            y -= D(22) * D(".6931471805599453")
        if p:
            y += rem(c, p, max(1, q))
        v += exp(y)
    return v


@cache
def line(k, b, j, u):
    _, f, _, r, h, _s, p = k
    d, _ = choices(r + h - 2)[j]
    db = 4 * 112 * 224 * r * b
    charge = 10 if r == 5 else 0
    z = min(112 * 224 * r * b, r * A, limit(charge) - h * A)
    z2 = min(112 * 224 * r * b, r * A)
    _c0, c1, c2 = cuts((8, 5))
    X = []
    L = []
    lo = max(6904 + locharge(u), tangents()[-1][0] * f, 5000 * p, 4760 * _s, 48000)
    for c in range((lo // 5000 + 1) * 5000, 350000, 5000):
        y = fn(c, 57, 0, k, 0, u) + 63 * fn(c, 17, 0, k, 0, u)
        L.append((2 * c * (c1 + log(y)), 2 * c))
    for c in range((lo // 5000 + 1) * 5000, 350000, 5000):
        c2a = c * 35 // 24
        x = ceil(d * (z + h * A))
        x2 = ceil(d * (z2 + h * A) * 24 * (10 if charge else 9) / (35 * 9))
        y = fn(c, 57, 25, k, charge, u) + fn(c, 21, 25, k, charge, u) * (
            D(db) / z + 63 * exp(-D(int(d * z)) * 4 / (7 * c))
        )
        y2 = fn(c2a, 57, 1, k, charge, u) * (
            D(db) / (4 * z2) + 16 * exp(-D(int(d * z2)) * 24 * 4 / (35 * 7 * c))
        )
        X.append(
            (
                D(7 * c)
                / 4
                * (
                    c2
                    + log(y * exp(D(4 * x) / (7 * c)) + y2 * exp(D(4 * x2) / (7 * c)))
                ),
                D(7 * c) / 4,
            )
        )
    return L, X


@cache
def par(key, b, n, j, g):
    u, f, _, r, h, s, p = key
    d, _ = choices(r + h - 2)[j]
    L, X = line(key, b, j, g)
    v, w = en(f, s, p, n)
    v += w * LN * (8 - g) / g
    a = D(max(0, (n - 13000) // 330)) * LN
    ii = lambda z: z[0] + z[1] * a
    p, c = min(L, key=ii)
    y, u = min(X, key=ii)
    return v, w, p, c, y, u, ceil(d * (224**2 * r * b + 3211264 * h))


@cache
def onecap(key, b, n, j, i, g):
    v, w, p, c, y, u, sec = par(key, b, n, j, g)
    q = D(i) * (LN if i >= 0 else D(".6931471805599453")) / 4
    t, l, x = ceil(v + w * q + D("1e-12")), ceil(p + c * q), ceil(y + u * q)
    if min(t, l, x) <= 0:
        return None
    return 224 * t + 110000, sec, l + 58000, max(l + 1, x) + 58000
