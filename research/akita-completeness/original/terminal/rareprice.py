from fractions import Fraction as F
from functools import cache
from itertools import pairwise

import primarychoice as pc
import singleopening as so
from onebody import P, alpha, bc, m
from rarecolumns import D2, D, weight
from tiltfield import rates, root, up

assert __debug__
o = so.o
rp = m.rp
ordinary = o.delta
original = bc.single
r = F(".0066")
beta = F(".656")
ratio = F("1.366")


def quadratic(a, b, c):
    assert c > 0 and 4 * a * c >= b * b


def constants():
    assert alpha == F(".99")
    mu = F(".454")
    nu = F(".176")
    assert tuple(x[0] for x in rp.profiles[:2]) == (mu, nu)
    u = rp.profiles[0][1:]
    v = rp.profiles[1][1:]
    quadratic(*(a * ratio - b for a, b in zip(u, v, strict=True)))
    quadratic(*(b * beta - F(".884") * a for a, b in zip(u, v, strict=True)))
    assert weight * nu <= F(".181")
    assert (mu - nu) * weight * (1 + r) < F(".29")
    assert (1 - mu) * (1 + nu * (weight - 1)) > beta * (1 - nu) * (
        1 + mu * (weight - 1)
    )
    assert beta / (1 - beta) > F("1.9")
    assert F(".205") < F(".454") ** 2 and F(2, 3) < F(".817") ** 2
    assert F(".454") * F(".116") <= F(".053")
    assert 6 * (beta / 192) ** 2 <= F(".009") ** 2
    assert 1 - beta / (1 + r) < F(".351")
    assert min(p for p, _ in rates()) >= F(".225")
    assert 2 * F("21.25") * 6468 / 10**6 <= F(".275")
    assert 1 / (1 - F(".091") * F(".275")) <= weight
    assert F("1.027") + mu * (1 - 1 / F("1.013")) <= F("1.04")


@cache
def shifted(j):
    phi = F(9 * j, 10**7 * 1024)

    def coeff(k, w):
        p = phi * F(271, 270)
        a = F("21.25") * 3234 / w
        c = pc.raw(j, k, w)[0] - p / (1 - 2 * p * a)
        assert c >= 0
        return (
            phi / (1 - 2 * a * phi) + F("1.01") * c,
            phi * (1 + a * phi / (1 - 2 * a * phi)) + c,
            c,
        )

    h, td, c = map(max, zip(coeff(3350, pc.b), coeff(855, pc.a), strict=True))
    raw, od = pc.merged(j, P.m.maxj[7], 1)
    assert (
        phi * 711**2 <= F(271, 270) * phi * 710**2
        and phi * 711 <= F(271, 270) * phi * 710
    )
    g2 = F(496 * 224, 4)
    Q = g2 * (weight - F(".454") * F(".89") * F(496, 512) / F("1.013"))
    assert h * (1 + 2 * h * Q / F(".88")) <= raw
    gain = (
        phi * 114688 * F(135, 2)
        + (od - td) * 496 * 12152 * F("21.25")
        - g2 * (h * F("1.04") + 101 * c)
    )
    return h, gain


@cache
def shifted_delta(i, h, j, p, lam):
    if j < 55:
        return ordinary(i, h, j, p, lam)
    assert i == 8 and F(".88") <= alpha - p
    raw, gain = shifted(j)
    before = o.sharpen
    try:
        o.sharpen = lambda *_: (raw,)
        cost = ordinary.__wrapped__(i, h, j, p, lam)
    finally:
        o.sharpen = before
    z = o.C.N.change(i, h, False) - o.C.N.change(i, h, True)
    w = F(35 if h else 100 - o.C.N.w[i], 100)

    def deduct(x):
        return min(o.C.N.missing(x, j, 7, F(1, 2)), o.C.N.missing(x, j, 7, w) - z)

    return cost + deduct(raw) - deduct(before(j, P.m.maxj[7], 1)[0]) - gain


def cap(A, Q, V):
    z = (
        F(".29")
        * F("2.072")
        * (
            D * F("2.072")
            + F("1.083") * A
            + F("1.031") * (F(".205") * ratio * Q + V / 3) / 4
        )
        / 16
    )
    z1 = z + r * D + V / 192
    return up(((1 + r) * A + z1) / F(".999")), z1


@cache
def geometry(t, t0, n, g, k, tail, f, u, j, Q, V, d, Yq, A):
    assert g == n == 0 and 0 <= d <= V
    p = bc.sigma[j]
    T = t / u
    S = 2 * p * T
    s0 = (F(".525") if k == F(".205") else F(".566")) * t0
    _, L, C, W = bc.limits(g, n, tail)
    G = C + s0 * W / (1 - s0 * root(L / 2))
    assert min(G, 1 - S * f) > 0

    def compress(z):
        return z / (1 + (1 / f - S) * z)

    c = G / (1 + G / f)
    cq = (G + F("1.9")) / (1 + (G + F("1.9")) / f)
    gu = compress(G)
    gq = compress(G + F("1.9"))
    _, z = cap(A, Q, V)
    S2 = S * (1 + r) / (1 - S * z)
    assert 0 < S2 * A < 1
    cut = min(d, f - cq)
    if Yq:
        cut = min(cut, ((1 - S * cq) / F(".525") - 2 / Yq) / T)
    assert cut >= 0
    loss = V - cut
    lo = D + max(Q, V)
    change = ((1 + r) * ratio - 1) * Q
    plus = (1 + r) * V
    base = c * change + 2 * max(cq * plus, loss * (D + V))
    at = gu * change + 2 * max(gq * plus, loss * (D + V) / (1 + S * (D + V)))
    N = (root(1 + S * lo) - 1) ** 2 / (S * S * F("1.9"))
    B = (
        r
        * (1 + r)
        * root((8 * D2) ** 2 + (A + root((ratio * Q) ** 2 + 2 * V * V)) ** 2)
    )
    norm = up(
        B
        + root(B * B + (1 + r) ** 2 * A * A + 2 * (1 + r) * (base + lo * lo / F("7.6")))
    )
    cost = up(S * S2 / (1 + r) * (at + N + B * norm / (1 + r)))
    cl = bc.cl
    w = f * 2 * T
    peak = cl.plans[-1] ** 2
    rho = up(
        cl.limit
        * p
        * max(((w + v) / (1 + bc.large * v)) ** 2 for v in (0, peak))
        / (1 - S * f)
    )
    assert rho < F(".30")
    excess = max(F(".351") * V, loss)
    row = (
        beta * A
        + (1 - beta + r) * D
        + F(".116") * Q * F(".205")
        + excess / 3
        + beta * V / 192
    )
    assert 2 * T * row <= peak
    block = (1 - beta + r) * D2 + F(".053") * Q + F(".817") * excess + F(".009") * V

    def count(b):
        x = (2 * T * (beta * b + block)) ** 2
        z = 12 * cl.base + cl.factor * x
        lip = cl.lipschitz**2 * (12 * w + root(12 * z)) / 246
        det = (
            p
            * (128 * cl.error(0) * z + 2 * cl.limit * (2 * T * norm) ** 2 / (1 - S * f))
            / (2 * (1 - rho))
        )
        return 12 * cl.constant + cl.linear * x + lip + det

    def bill(a, b):
        v = S2 * root(A * A - a * a)
        return bc.pp.lg(1 / (1 - v)) - v + (S2 * a) ** 2 / 2 + cost + count(b)

    grid = (A * i / 32 for i in range(33))
    H = up(max(bill(a, b) for a, b in pairwise(grid)))
    return H, up(gu / u), up(gq / u)


def single(t, t0, n, g, k, b, d, tail, A, u, q, v, Y, Yq, *, Q, V):
    before = original(t, t0, n, g, k, b, d, tail, A, u, q, v, Y, Yq)
    f = cap(A, Q, V)[0]
    old = bc.geometry, bc.peak

    def extended(*args):
        return geometry(*args, Q, V, u * v, Yq, A)

    try:
        bc.geometry = extended
        bc.peak = lambda *_: F(0)
        after = original.__wrapped__(t, t0, n, g, k, b, d, tail, f, u, q, v, Y, Yq)
    finally:
        bc.geometry, bc.peak = old
    assert before is not None and after is not None
    return max(before, after)
