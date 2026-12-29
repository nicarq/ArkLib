import sys
from itertools import pairwise
from pathlib import Path

sys.path.append(str(Path(__file__).resolve().parents[1] / "terminal"))
from fractions import Fraction as Q
from functools import cache
from math import isqrt, log

import earlytrace as a
import schurtrace as b
from certificate import P, cos_range, sin_range

assert __debug__
s = b.s
kappa = Q(".2625")
tau = Q("4.896")
charge = Q(".073")
dn = 14 * charge


def angular():
    assert max(h - l for l, h in (cos_range(4 * i) for i in range(256))) <= 11
    mean = [-1] * 16 + [-2] * 48 + [-1] * 16 + [0] * 48
    for f in range(1, 128, 2):

        def part(root, f=f):
            lo = sum(x * root(4 * f * i)[1] for i, x in enumerate(mean))
            hi = sum(x * root(4 * f * i)[0] for i, x in enumerate(mean))
            return max(-lo, hi)

        assert part(cos_range) ** 2 + part(sin_range) ** 2 <= 4 * 3200 * P**2
        for p in range(128):
            y = [0] * 128
            for i in range(128):
                x = cos_range(4 * (f * i - p))[0]
                j = i // 16 % 4
                z = i % 16 * 4
                if j == 0:
                    y[z + i // 64 * 64] += x
                elif i < 64:
                    y[z + j] += x
                    y[z + 64 + 4 - j] += x
                else:
                    y[z + 64 + j] += x
                    y[z + 4 - j] -= x
            assert (
                64 * (sum(map(abs, y)) + 224 * 11) ** 2 <= 818006 * cos_range(4)[0] ** 2
            )
    b.quartet()
    assert b.bound() < 405000000


def wh(w):
    from tiltcohort import shifted

    t = s / w
    R = Q(17, 20)
    u = shifted(8 * t * R, 3, 128)
    v = shifted(8 * t / R, 4, 128)
    x = shifted(8 * t, 4, 128)
    y = shifted(16 * t, 4, 64)
    return Q(5 * (u + v) + 4 * x + 2 * y, 16000) + Q(11, 1000)


def root(x):
    return Q(1 + isqrt(int(10**16 * x)), 10**8)


@cache
def det(n):
    v = []
    for i in range(5, 181, 5):
        t = Q(i, 10**6)
        r = 1 - 4760 * t
        v.append((t, n * a.logup(1 / r) + t * n * 3200 / r))
    return v


def raw(k, n):
    return min((v + k + Q("4.2")) / t for (t, v) in det(n))


def bands():
    assert 64 * a.eta**2048 * a.ex(-Q("4.2")) < 1
    tab = a.grid()
    op = [(x, a.opening(Q(x, 10**8))) for x in tab]
    F = []
    for k in range(1, 101):
        e = a.bounds(tab, k)[0] * 10**6
        o = (Q("3.44") + min(Q("50.47"), min((z + k) * 100 / x for x, z in op))) * 10**6
        d = (
            min(648000000, 2 * (109 * raw(k, 128) + 8 * raw(k, 16)))
            if k < 100
            else 648000000
        )
        F.append((e, o, d))
    assert all(x <= y for p, q in pairwise(F) for x, y in zip(p, q))
    assert F[-1][0] >= 230080000 and F[-1][1] >= 53910000
    return F


def high(e, o, d, w, h, n):
    U = 2 * kappa * s * (d + 405000000) / h
    V = 2 * kappa * s * 112 * e / (w + h)
    B = (kappa * tau) ** 2 * (
        root(d * dn) + root(405000000 * charge) + root(o * 112 * n * charge)
    ) ** 2
    f, g, k, m, t = map(float, [U, V, B, e, s])

    def trial(j):
        if f + g >= j:
            return 1e9
        u = f / j
        v = g / (j - f)
        z = 224 * 1024 * a.hconst(j) - 58.8 * (
            81000000 * log(1 - u) / u + m * log(1 - v) / v / (1 - u)
        )
        return t * (z / j + k / (j - f - g))

    j = min(range(42000, 110001, 500), key=trial)
    u = U / j
    v = V / (j - U)
    return s * (
        (
            224 * 1024 * a.hconst(j)
            + Q("58.8") * (81000000 * b.phi(u) + e * b.phi(v) / (1 - u))
        )
        / j
        + B / (j - U - V)
    )


def combined(F, l, r, w, h, n):
    x = Q(0)
    for k in range(l + 1, r + 1):
        d = min(Q(0), Q("2.610") - k)
        x += a.ex((high(*F[k - 1], w, h, n) / h + d) / 8) ** 8
    return h * (a.logup(max(1, x * a.ex(40))) - 40)


def price(F, jobs, n):
    full = Q(0)
    end = 0
    for l, r, W, H in jobs:
        assert end == l
        end = r
        w, h = Q(W, 100), Q(H, 100)
        z = 1 - w - h
        assert z > 0
        fixed = s * (1024 * 9632 + 4816 * (1888 + 240) + 224 * 192 + 56 * 512) - Q(
            96 * 109, 100
        )
        m = (
            Q(1, 100)
            + fixed
            + w * wh(w)
            + z * b.images(s / z)
            + b.opening(s)
            + kappa * tau**2 * (dn + n * charge) / 2
        )
        v = combined(F, l, r, w, h, n)
        full += a.ex(m + v)
        print("part", n, l, r, W, H, float(m), float(v), float(m + v), flush=True)
    assert end == 100
    return a.logup(full)


if __name__ == "__main__":
    angular()
    F = bands()
    for n in range(5):
        plan = [(0, 10, 62, 30), (10, 30, 53, 42), (30, 100, 53, 44)]
        v = price(F, plan, n)
        print("total", n, float(v), flush=True)
        assert v <= Q([1674, 1779, 1855, 1932, 2012][n], 100)
