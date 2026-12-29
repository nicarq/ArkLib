from fractions import Fraction as F
from functools import cache

from periodicrow import cl, limits, pp
from tiltfield import angular, rates, root, simple, up

assert __debug__
small = F(".2625")
large = F(".283")
ceiling = F(".987")
sigma = (small, large)
mesh = 24


@cache
def edges(a):
    return tuple(
        (a * i / mesh, root(a * a * (mesh * mesh - (i - 1) ** 2) / mesh**2))
        for i in range(1, mesh + 1)
    )


@cache
def slopes(a, s0, s):
    assert s0 < s and s * a <= ceiling
    out = []
    for r, lo in edges(a):
        c = (s - s0) * r * lo / ((1 - s * r) * (1 + s * lo))
        z = (1 - s0 * r) / (1 - s * r)
        out.append((up(z * (1 + s0 * lo) / (1 + s * lo)), up(c)))
        out.append((up(z), 0))
    return out


@cache
def bound(a, s0, s, g, k):
    if s <= s0:
        return g
    return max(z * g + c * k for z, c in slopes(a, s0, s))


@cache
def peak(a, s, c):
    def K(r, lo):
        z = r / (1 - s * r)
        b = lo / (1 + s * lo)
        return min((z + b) ** 2 / 4, (z + b) * (b + c))

    return root(max(K(r, lo) for r, lo in edges(a)))


@cache
def determinant(w, p):
    y = w * p
    assert 0 <= y <= ceiling
    rho = F(".30")
    assert p * cl.limit * max(
        (w + v) ** 2 / (1 + large * v) ** 2 for v in (F(0), cl.plans[-1] ** 2)
    ) <= rho * (1 - y)
    extra = F(0)
    for v in (F(0), cl.plans[-1] ** 2):
        extra = max(
            extra, p * cl.limit * (w + v) ** 2 / ((1 + large * v) ** 2 * (1 - y))
        )
    rho = up(extra)
    assert w**2 < cl.plans[-1] ** 4

    def calc(X):
        base = pp.lg(1 / (1 - y)) - y if not X else y * y / 2
        C = 12 * cl.base + cl.factor * X
        det = (
            p
            * (
                128 * cl.error(0) * C
                + 2 * cl.limit * (w**2 - X) / (1 - y)
                + 2 * cl.limit * X
            )
            / (2 * (1 - rho))
        )
        return base + 12 * cl.constant + cl.linear * X + det

    lip = (
        cl.lipschitz**2 * (12 * w + root(12 * (12 * cl.base + cl.factor * w * w))) / 246
    )
    return up(max(calc(0), calc(w * w)) + lip)


@cache
def geometry(t, t0, n, g, k, tail, a, u, j):
    p = sigma[j]
    s = 2 * p * t
    s0 = 2 * p * t0
    f = a / u
    assert s * f <= ceiling
    _, L, C, W = limits(g, n, tail)
    A = 1 + k * n * g / (1 - g)
    assert s0 * pp.root(L / 2) < 1
    G = C + s0 * W / (1 - s0 * pp.root(L / 2))
    c = up(bound(a, s0, s / u, G, A) / u)
    d = up(bound(a, s0, s / u, G + F("1.9"), 1) / u)
    H = determinant(up(2 * t * f), p)
    return H, c, d


@cache
def single(t, t0, n, g, k, b, d, tail, a, u, q, v, Y, Yq):
    A = 1 + k * n * g / (1 - g)
    costs = []
    for j in range(1 if n or Yq else 2):
        p = sigma[j]
        s = 2 * p * t
        f = a / u
        if s * f > ceiling - F(1, 10**6):
            continue
        H, c, dq = geometry(t, t0, n, g, k, tail, a, u, j)
        ku = A + s * c
        kq = 1 + s * dq
        if Yq:
            a0 = max(0, t * q - 1 / (2 * small * ku) + F(1, Y))
            assert 0 <= a0 <= t * q
            lead = a0 * Y + pp.lg(1 / (1 - (t * q - a0) * 2 * small * ku))
            extra = []
            for p1, z in rates():
                K = 1 / p1 - 1 / small + 1 / (small * kq)
                a1 = max(0, t * v - K / 2 + F(2, Yq))
                if a1 <= t * v:
                    extra.append(
                        z / 2 + a1 * Yq + 2 * pp.lg(1 / (1 - 2 * (t * v - a1) / K))
                    )
            if extra:
                costs.append(H + lead + min(extra) + pp.rates[-1][1] / 2)
            continue
        if s * v * kq >= 1:
            continue
        if j:
            K = peak(f, s, dq)
            N = K * root(1 - F(".875") ** 2)
            if s * v * (kq + s * N * 1024 * root(d) / 6) >= 1:
                continue
            assert b > 0 and d > 0
            U = max(c, f / (1 - s * f)) + K
            lead = angular(t, q, Y, b, d, c, N, U)
        else:
            lead = simple(t, q, Y, ku, g, n)
        costs.append(H + lead + 2 * pp.lg(1 / (1 - s * v * kq)))
    assert all(isinstance(vv, F) for vv in costs)
    return min(costs, default=None)
