from fractions import Fraction as F
from functools import cache
from math import ceil, sqrt

from coherent import pp
from dualcert import adj

assert __debug__
err = F(".00082")
var = F(".283")
scale = 10**9


def up(x):
    return F(ceil(scale * x), scale)


@cache
def params():
    out = []
    assert F(2) * F(".63") * F(".08") / 123 < err
    assert F(9, 32) + err <= var
    for i in range(250, 325, 5):
        h = F(i, 1000)
        p = h / (1 + h)
        m = p + err
        b = p * (1 - 3 * p) / 24
        assert F(1, 5) <= p <= F(1, 4) and b > 0
        assert p * (F(1, 24) + (1 - 3 * p) / 12) >= F(1, 120)
        out.append((adj(h), m, b))
    return tuple(out)


def envelope(t, tr, sq, c, w, b, d):
    f = pp.root(F(sq, 2))
    s = 2 * t * var
    assert s * f < 1
    J = 1 / (1 - s * f)
    det = s * tr / 2 + (pp.lg(J) - s * f) * sq / (2 * f * f)
    val = []
    for z, m, r in params():
        a2 = up(m / 2 + t * m * m * (c + s * w * J))
        a4 = up(r * b + t * J * 8 * r * m * pp.root(w * d))
        a6 = up(16 * t * J * f * r * r * d)
        val.append((z, a2, a4, a6))
    return det, tuple(val)


def poly(row, y):
    z, a, b, c = row
    return z + y * (a + y * (b + y * c))


@cache
def angular(t, q, Y, tr, sq, c, w, b, d):
    assert 0 < t <= F(".091") and q > 0 and Y > 0
    H, table = envelope(t, tr, sq, c, w, b, d)
    modes = tuple(tuple(map(float, row)) for row in table)
    e = 4 * t * q
    R = 240
    assert e * Y < 4 * R
    L = pp.root(Y)

    def evalshort(j):
        val = min(poly(row, j * j) for row in table)
        return up(val - j * Y / L)

    caps = [evalshort(j) for j in range(33)]

    def values(lo, hi):
        m = F(lo + hi, 2)
        at = float(m * e)
        B = min(32, int(sqrt(float(lo * e))))
        if lo * e < B * B:
            B -= 1
        assert 0 <= B <= 32 and lo * e >= B * B
        J = min(range(B + 1), key=lambda j: caps[j])
        k = min(range(len(modes)), key=lambda j: poly(modes[j], at))
        if e * hi <= 1024 and poly(modes[k], at) <= float(caps[J]) + sqrt(
            float(at * Y)
        ):
            row = table[k]
            return [poly(row, i * e) - i for i in (lo, hi)]
        v = pp.root(t * q * Y / m)
        return [caps[J] + (m + i) * v - i for i in (lo, hi)]

    cost = 0
    for lo in range(0, R, 3):
        cost += F(3, 2) * sum(pp.eu(x) for x in values(lo, lo + 3))
    tail = min(caps[j] for j in range(33) if j * j <= R * e)
    cost += pp.eu(tail + 2 * pp.root(t * q * Y * R) - R) / (1 - pp.root(t * q * Y / R))
    return H + pp.lg(cost)


def clip(Y, b):
    cos = 1 - F(22, 7) ** 2 / (2 * 32**2)
    r = Y / pp.root(Y)
    return min(
        z + m * j * j / 2 + h * b * j**4 - j * r * cos
        for z, m, h in params()
        for j in range(10, 36)
    ) + pp.lg(F(32))


if __name__ == "__main__":
    for j in range(170, 251, 10):
        t = F(".07")
        val = angular(
            t,
            F(j, 100) / t,
            50,
            145,
            245,
            F(".60"),
            F("5.5"),
            F(".00136"),
            F(".0000025"),
        )
        print(j, float(val))
    print(float(clip(50, F(".0015"))))
