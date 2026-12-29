from fractions import Fraction as F
from functools import cache
from math import ceil, factorial

from dirprice import bounds, levels
from localtilt import MAX_RADIUS, ORDER, RAD, THETA, price, radical, terms, up

assert __debug__
Q = 3 / THETA
C = Q / 3072


def slope(a, t):
    return sum(i * a[i] * t ** (i - 2) for i in range(2, 7))


def scalar(a, right):
    p = 1 + a[0] * Q / 512
    l = a[1] / p
    w = 0
    scale = 128
    for j in range(ceil(right * scale)):
        x = F(j, scale)
        y = x + F(1, scale)
        u = C * (a[1] + x * slope(a, x))
        w = max(w, (slope(a, y) - l * u) / (2 * (p + x * u)))
    return l, up(w)


@cache
def moment(k, v, f, x, eta):
    (a, b), tr = terms(k, v, f)
    y = {2: a * x * x + b}
    dy = {2: 2 * a * x}
    for n, s, t in tr:
        w = (s * x + t) ** (n - 1)
        y[n] = w * (s * x + t)
        dy[n] = n * s * w
    for m in (y, dy):
        m[3] = (eta * m[2] + m[4] / eta) / 2
        m[ORDER] *= 3

    def add(m, second):
        return sum(
            w * F((2**n - 2 if second else 1), factorial(n)) for n, w in m.items()
        )

    return tuple(add(m, second) for second in (False, True) for m in (y, dy))


def envelope(k, v, f, limit, eta):
    assert RAD < limit <= MAX_RADIUS and eta > 0
    a = price(k, v, f, Q)
    z, dz, g, dg = moment(k, v, f, RAD, eta)
    r, _, b, _ = moment(k, v, f, limit, eta)
    xi, top = radical(g), radical(b)
    l, h = scalar(a, top)
    fixed = a[0] + l * xi / 2
    cost = l / (2 * xi) + h
    y = fixed + THETA * 1024 * z + cost * g
    slope = THETA * 1024 * dz + cost * dg
    extra = (fixed + THETA * 1024 * r + cost * b - y - (limit - RAD) * slope) / (
        limit - RAD
    ) ** 2
    assert extra >= 0 and slope > 0
    m = up(slope / (1024 * RAD), 10**5)
    n = up(extra / 512, 10**5) - m
    return up(y + (1024 * RAD * m - slope) * RAD, 1000), m, n


def check():
    for x, (k, v, f) in zip(levels, bounds, strict=True):
        a, b = terms(k, v, f * 10**6)
        H2 = a[0] * RAD**2 + a[1]
        H4 = (b[0][1] * RAD + b[0][2]) ** 4
        eta = up(radical(H4 / H2), 100)
        out = []
        for limit in (F(".96"), MAX_RADIUS):
            out.extend(envelope(k, v, f * 10**6, limit, eta))
        print(x, float(eta), *map(float, out), flush=True)


if __name__ == "__main__":
    check()
