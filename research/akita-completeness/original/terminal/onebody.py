from contextlib import contextmanager
from fractions import Fraction as F
from functools import cache
from math import ceil

import balancecurve as bc
import maskpower as m
from balancecurve import limits, pp, root, up
from lowerpair import bounds
from maskpower import C, J, P, alpha, rp
from tiltfield import simple

assert __debug__
original = C.raw


@cache
def sharpen(j, k, n):
    assert n == 1 and 40 <= j <= 100
    B = F(31, 2) * J * 224
    phi = F(9 * j, 1024 * 10**7)
    p = phi * F(271, 270)
    y = 20 * phi
    lookup = {P.m.maxj[d]: K for d, K in bounds.items()}
    b = lookup.get(k, k) * (F(C.bigexp(y * B), C.Q) - 1 - y * B) / (10 * B**2)
    w = p * F(85, 4) * 3234 / F(".9")
    assert 2 * w < 1
    return p / (1 - 2 * w) + b, p * (1 + w / (1 - 2 * w)) + b


@cache
def public(i, h, r, j, j0, x, y):
    C.raw = P.m.raw = original
    try:
        t0 = rp.public(r, h, i, j0, x, y)[0]
    finally:
        C.raw = P.m.raw = sharpen
    t, g, n, z, e = rp.public(r, h, i, j, x, y)
    delta, cost = m.fixed(t0)
    assert 40 <= j <= j0 <= 100 and (not h or j == 60)
    assert 0 < t <= t0 <= F(".091")
    return t, t0, g, n, z, e - m.inflation(t) + t * m.mass * cost, delta


@cache
def slices(a, s0):
    size = 24
    if s0 * root(2 * a * a) <= F(".999"):
        return ((a, s0),)
    out = []
    for i in range(size):
        h = a * (i + 1) / size
        y = a * i / size
        if 2 * h * h >= a * a >= 2 * y * y:
            z = root(2 * a * a)
        else:
            z = max(w + root(a * a - w * w) for w in [h, y])
        r = min(s0, F(".999") / a, 2 / (1 / s0 + z / F(".999")))
        out.append((h, r))
    return tuple(out)


@cache
def geometry(t, t0, n, g, k, tail, a, u, j):
    p = bc.sigma[j]
    s = 2 * p * t
    assert a * s / u <= bc.ceiling
    _, L, Z, W = limits(g, n, tail)
    A = 1 + k * n * g / (1 - g)
    test = 0 if n or k == F(".205") else 1
    tbar = 2 * bc.sigma[test] * t0
    assert tbar * pp.root(L / 2) < 1
    G = Z + tbar * W / (1 - tbar * pp.root(L / 2))

    def price(G, A):
        return up(max(bc.bound(b, v, s / u, G, A) for b, v in slices(a, tbar)) / u)

    H = bc.determinant(up(2 * t * a / u), p)
    return H, price(G, A), price(G + F("1.9"), 1)


@contextmanager
def settings():
    old = (P.steps, P.rate, bc.geometry)
    with m.settings():
        try:
            C.Jbound = J
            P.rate = 34
            C.raw = P.m.raw = sharpen
            bc.geometry = geometry
            yield
        finally:
            C.raw = original
            P.steps, P.rate, bc.geometry = old
            P.price.cache_clear()
            m.grade.cache_clear()
            bc.single.cache_clear()


def diagonal(t, g, n, u, Yq):
    w = t / (u * alpha)
    assert w / (1 - g) <= F(".5")
    assert 128 * t / u * F("4.45") <= min(59, 81 * (1 - g * n / 12))

    def gain(v, r):
        a = m.peak
        return (
            31
            - 128 * a
            + F(".66")
            + 4 * a * (1 + F(".15") * (1 + F(".8") * v))
            + 64 * a * (1 - a) * r
        )

    fee = t * (
        F("3.45") * gain(w, w * F("1.6")) + gain(w / (1 - g), F("1.6") * w / (1 - g))
    )
    if Yq:
        fee += alpha * u * max(0, 128 * t / u * F("3.45") - F(81, 2)) * F(".043")
    return fee


@cache
def mgf(y):
    assert 0 < y < F(".003")
    return pp.lg(F(sum(C.bigexp(y * i * i) for i in range(-16, 16)), 32 * C.Q))


@cache
def delta(i, h, j, p, lam):
    P.steps = P.steps[:i] + (j,) + P.steps[i + 1 :]
    d = min(7, i if i < 9 else i - 3)
    raw = sharpen(j, P.m.maxj[d], 1)[0]
    phi = F(9 * j, 1024 * 10**7)
    eps = raw / phi - 1
    K = F(38)
    E = eps * K / (K + 1)
    T = K / (K + 1)
    D = F(".08")
    a = F(".07")
    b = F(".04")
    qx = 1 - a - b
    x = phi / p
    y = x * (1025 + 1 / (eps * (1 + K)) + T * T / (D + E)) / qx
    wt = 2 * D * x * 22 * 4 * 3234 / a
    assert (
        0 < wt < 1 and 0 < y <= F(".00126") and 2 * x * 16 / (eps * qx) <= F(".0035")
    ), (i, h, j, float(wt), float(y), float(2 * x * 16 / (eps * qx)))
    det = up(4 * 12152 * D * x * 22 * pp.lg(1 / (1 - wt)) / wt)
    chi = (
        2 * F(".01413") * lam
        + (15 * F(".014163") * F(15, 16) * lam) ** 2 / (4 * qx)
        + F(".000073") * lam**2 / b
    )
    A = x / qx / (E - 962 * x / qx)
    assert 0 < A < F(".0002") and 2 * y * 256 < F(".69")
    cost = det + chi + qx * (32 * mgf(y) + 96 * mgf(2 * y) + 224 * A + F(".02"))
    z = C.N.change(i, h, False) - C.N.change(i, h, True)
    w = F(35 if h else 100 - C.N.w[i], 100)
    ca = p * (16 * cost + F(".06"))
    return max(
        ca - C.N.missing(raw, j, d, F(1, 2)), ca - C.N.missing(raw, j, d, w) + z
    ) - max(z, 0)


@cache
def lowbound(q, v, k, g, n, Y, width):
    A = 1 + k * n * g / (1 - g)

    def knot(j):
        r = F(".049") * width / (2 * j)
        assert r < 1
        c = 1 / (1 - r * r / 2) ** 2
        return simple(F(1), q, Y, A * c, g, n) + pp.lg(j + 1)

    return min(knot(j) for j in {ceil(width / 3), ceil(width / 5)}) + 2 * pp.lg(
        1 / (1 - F(".525") * v)
    )


def prices(i, h, j, t, t0, g, n, tail, q, v, Y, k, b=0, d=0, Yq=0, *, width, lam, c, f):
    assert not Yq or Yq > 1
    assert (k == F(".205")) == (f > 0) and (n == 0) == (i == 8)
    T = 540 + 185 * n * g / (1 - g) + 90 * tail
    a = root(F(T, 2))
    p = min((1 - t * (1 + m.fixed(t0)[0]) / m.theta) / alpha, t * F("1.16"))
    u = 1 - p
    assert (
        0 < p < 1 and 0 < c < t * q / p and 0 <= f <= F("1.4") and 0 <= lam <= F("4.8")
    )
    assert all(32 * (1 - v) >= 38 * v for v, *_ in rp.profiles)
    assert m.peak - F(".2") < F(".043")
    assert alpha * p <= 1 - t * (1 + m.fixed(t0)[0]) / m.theta
    h1 = bc.single(
        t,
        t0,
        n,
        g,
        k,
        b,
        d,
        tail,
        a,
        u,
        (q - p * c / t) / u,
        max(F(0), v - p * f / t) / u,
        Y,
        Yq,
    )
    assert h1 is not None, (i, h, j, t, t0, k, Y, Yq)
    h0 = lowbound(c, f, k, g, n, Y, width)
    return (
        delta(i, h, j, alpha * p, lam)
        + alpha * (p * h0 + u * h1 - F(".9") * (t * v - p * f))
        + diagonal(t, g, n, u, Yq)
    )
