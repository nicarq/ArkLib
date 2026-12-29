from fractions import Fraction as F
from functools import cache
from math import ceil

from certificate import CYL, MASS, P, exp_up, mag, power_up
from colexratio import logupper, prices, ratio

assert __debug__


@cache
def bulk(k, n):
    return k <= 1 or 30 * (n - k) >= 95 * (k - 1)


def savings(v, z):
    out = [0] * 9
    for a in range(9, 17):
        e = v[a]
        x, y, _ = z[a]
        for b in range(a % 2, 17 - a, 2):
            xx, yy, _ = z[b]
            both = mag((x[0] + xx[0], x[1] + xx[1]), (y[0] + yy[0], y[1] + yy[1]))
            loss = 2 * P + v[a] + v[b] - max(2 * P, both)
            e = min(e, 95 * P * loss // (125 * P + 30 * v[b]))
        out.append(max(0, e))
    return tuple(out)


def penalty(B, r, w):
    t = F(B, P)
    pen = 0
    for n, k, f, count in CYL:
        if n >= 121:
            assert bulk(k, n)
            continue
        m = min(31, 121 - n) if bulk(k, n) else 31
        if not m:
            continue
        u = max(F(0), (k - n * r / (1 + r * t)) * t)
        q = exp_up(u)
        delta = (1 + F(w, P)) ** m - 1
        pen += ceil(count * q * (1 + t) ** len(f) * delta / MASS)
    return pen


@cache
def logprice(v, e, z):
    B = max(v)
    if not B:
        return P, (F(0),) * 17, F(0)
    pr = prices(B, e)
    a, b, c = pr
    assert 0 < c <= b <= a < 1 and B <= P
    d = 1 + 3 * (a - b) / (a * (1 + F(B, P) * b)) + (a - c) / (a * (1 + F(B, P) * c))
    L = tuple(logupper(F(h, P) * a) for h in v)
    H = max(L[i] * 256 / i**2 for i in range(1, 17))
    assert H >= max(L) and H > 0
    mu = max(0, (1 - F(exp_up(-12 * d * H), P)) / (12 * d * H))
    keep = savings(v, z)
    keep = tuple(min(k, j // 10) for k, j in zip(keep, v)) if e <= 110000 else (0,) * 17
    base = ratio(B, pr)
    K = power_up(base + penalty(B, a, max(keep)), 12)
    N = tuple(logupper(F(h - k, P) * a) for h, k in zip(v, keep))
    m = max(u - t for u, t in zip(L, N))
    rho = (F(exp_up(84 * m), P) - 1) / (84 * m) if m else 1
    cost = min((mu * d * u - 14 * rho * (u - t)) / (128 * t) for u, t in zip(L, N) if t)
    assert all(0 <= t <= u and (u == 0 or t > 0) for u, t in zip(L, N))
    assert (768 * H + 2) * cost <= 1
    return K, N, F(int(cost * P) - 1, P)
