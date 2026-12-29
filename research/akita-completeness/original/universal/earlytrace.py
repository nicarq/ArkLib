import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "l3"))
from fractions import Fraction as Q
from functools import cache
from math import ceil

from certificate import P, exp_up
from earlier import abs_hat

assert __debug__
q = 2**32 - 99
eta = Q(2**32, q)


def ex(x):
    return Q(exp_up(Q(x)), P)


def logup(x):
    a, b = 0, 10**9
    while b - a > 1:
        k = (a + b) // 2
        if x * ex(-Q(k, 64 * 10**6)) ** 64 <= 1:
            b = k
        else:
            a = k
    assert x * ex(-Q(b, 64 * 10**6)) ** 64 <= 1
    return Q(b, 10**6)


def mask():
    def bad(odd, z, a, n):
        z, a = Q(z, 100), Q(a, 100)
        v = {0: Q(1)}
        for _ in range(4):
            v = {
                i: v.get(i, 0) + z * (v.get(i - 1, 0) + v.get(i + 1, 0))
                for i in range(min(v) - 1, max(v) + 2)
            }

        def pen(i):
            return (abs(i) == 1) if odd else i * i

        g = sum(x * ex(-a * pen(i)) for i, x in v.items())
        return ex(a * n) * g**1024 * (1 + 2 * z) ** (4 * 384) / (2**129 * z**31) ** 44

    assert bad(False, 21, 114, 300) + bad(True, 17, 180, 125) < Q(1, 2**195)
    for u in range(128):
        assert (
            sum(
                (8 * j + ((u - p) % 128) // 16) % 11 < 8
                for j in range(11)
                for p in range(128)
            )
            == 1024
        )
    for h in range(1, 129):
        r = min(120, h * h)
        assert abs_hat([1] * 8, h) * ex(Q(157 * r, 100000)) <= 1
    assert (1 + 63 * ex(-Q(157 * 960, 100000))) * ex(Q(149 * 960, 100000)) <= 64


def zbound(h):
    if h == 0:
        return Q(1)
    n = 125 * min(120, h * h)
    if h <= 32:
        n = max(n, 300 * min(Q(15, 2), h * h))
    return ex(-Q(149, 100000) * n)


def digit(i):
    l = (i + 8) % 16 - 8
    m = ((i + 8) // 16 + 8) % 16 - 8
    return l * l + m * m


@cache
def cell(s):
    a = [exp_up(s * digit(i)) for i in range(256)]
    b = [P * P // exp_up(-s * digit(i)) for i in range(256)]

    def coeff(i):
        if not i:
            return Q(sum(a), 256 * P)
        return (abs_hat(a, i) + Q(sum(x - y for x, y in zip(a, b)), 256)) / P

    return coeff(0) + 2 * sum(zbound(i) * coeff(i) for i in range(1, 129))


def low(s):
    x = 32768 * s
    f = cell(x) ** 4 * cell(2 * x) ** 12 + Q(16**16, 2**195) * ex(117440512 * s)
    return logup(f * eta**2048 * Q(1000000002, 10**9))


def opening(s):
    t = 24640 * s
    d = sum(ex(t * i * i) for i in range(-8, 8)) / 16
    assert ex(t * 16) <= d**8
    return logup(eta**4 * d**32 + Q(11, q**4) * ex(3520 * 14336 * s))


def initial():
    t = Q(8, 1000)
    d = lambda w: sum(ex(t * w * i * i) for i in range(-4, 4)) / 8
    p = (
        eta**2048
        * d(1) ** 5120
        * d(2) ** 15360
        * ex(t * (4 * 3584 - 245000) / 128) ** 128
    )
    assert p < Q(1, 2**160)
    m = 16 * 3584 * (110 * 256 - 44 * 256) + 245000 * 1024
    assert m <= 1250000000
    return m


def hconst(b):
    return max(0, max(b * i * i - (256 * i - 136) ** 2 for i in range(1, 9)))


def hit(k):
    cap = (Q(5873, 100), 0, 0)
    for b in [42325, 47500, 51500, 54000, 56000, 58000, 60000, 61000]:
        for z in [70, 80, 85, 90, 92, 94, 95, 96, 97, 98, 99]:
            u = Q(z, 100)
            a = Q(21, 40) * 64 * 1250000000
            y = Q(
                917504 * hconst(b) + a * (k + Q(1, 1000) + logup(1 / (1 - u))) / u,
                b * 10**6,
            )
            cap = min(cap, (y, b, z))
    return cap


def grid():
    out = {}
    for i in range(5, 161, 5):
        s = Q(i, 10**8)
        a = low(s)
        b = opening(s)
        out[i] = a + b
        print("K", i, float(a), float(b), float(a + b), flush=True)
    return out


def bounds(g, k):
    w = min([(Q(16791, 100), 0)] + [((u + k) * 100 / x, x) for x, u in g.items()])
    h = hit(k)
    return (w[0] + h[0] + Q(344, 100), w, h)


if __name__ == "__main__":
    mask()
    print("initial", initial(), flush=True)
    g = grid()
    for k in range(1, 101):
        e, w, h = bounds(g, k)
        print("E", k, ceil(e * 1000), w[1], *h[1:], flush=True)
