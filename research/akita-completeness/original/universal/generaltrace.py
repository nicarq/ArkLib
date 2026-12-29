from fractions import Fraction as Q
from functools import cache
from math import log

import earlytrace as early
import extprice as ext
import schurtrace as schur
import sharpfull as sharp

assert __debug__
s = schur.s
q = 2**32 - 99
import itertools

import genc


@cache
def high(e, w, h, L):
    def trial(b):
        t = 0.525 * float(s) / b
        u = t * L / float(h)
        if u >= 1:
            return 1e20
        v = t * 112 * e / (float(w + h) * (1 - u))
        if v >= 1:
            return 1e20
        return (
            224 * 1024 * early.hconst(b)
            - 58.8 * (80.3e6 * log(1 - u) / u + float(e) * log(1 - v) / v / (1 - u))
        ) / b

    b = min(range(42000, 115001, 500), key=trial)
    t = Q(21, 40) * s / b
    u = t * L / h
    v = t * 112 * e / ((w + h) * (1 - u))
    return (
        s
        * (
            224 * 1024 * early.hconst(b)
            + Q(294, 5) * (80300000 * schur.phi(u) + e * schur.phi(v) / (1 - u))
        )
        / b
    )


@cache
def combined(E, l, r, w, h, L):
    x = Q(0)
    for k in range(l + 1, r + 1):
        d = Q(0) if k == 1 else Q("1.694") - k
        x += early.ex((high(E[k - 1], w, h, L) / h + d) / 4) ** 4
    return h * (early.logup(max(1, x * early.ex(40))) - 40)


@cache
def chunk(w, k):
    t = s / w
    R = Q(17, 20)
    n = 128 if k != -1 else 64

    def rate(d, t):
        return sharp.revised(t, d, n, Q(3, 32))

    if k == -1:
        return rate(3, 16 * t)
    if k % 2 == 0:
        return rate(k // 2, 8 * t)
    return Q(rate(k // 2, 8 * t * R) + rate(k // 2 + 1, 8 * t / R), 2)


@cache
def W(w, m):
    return (
        ((3 - m) * chunk(w, 6) + (4 + m) * chunk(w, 5) + chunk(w, -1)) / 8000
        + Q(".011")
        if m in (0, 1)
        else (7 * chunk(w, m) + chunk(w, -1)) / 8000 + Q(".011")
    )


@cache
def images(x, N):
    return Q(1, 1000) + Q(1888, N) * (
        32 * ext.logup(ext.digit(N * x)) + 96 * ext.logup(ext.digit(2 * N * x))
    )


def price(E, M, L, N, jobs):
    total = 0
    end = 0
    for l, r, X, Y in jobs:
        assert l == end
        end = r
        w, h = Q(X, 100), Q(Y, 100)
        t = 1 - w - h
        assert t > 0
        fixed = s * (1024 * 9632 + 4816 * (1888 + 240) + 224 * 192 + 56 * 512) - Q(
            "104.64"
        )
        n = Q(1, 100) + fixed + w * W(w, M) + t * images(s / t, N) + schur.opening(s)
        v = combined(E, l, r, w, h, L)
        total += early.ex(n + v)
    assert end == 100
    return early.logup(total)


def lists():
    for t in range(65, 109):
        J = {
            i
            for i in range(1024)
            if 16768 + 11 * i < (t + 1) * 256 and 16768 + 11 * i + 11 > t * 256
        }
        C = {
            i
            for i in J
            if t * 256 <= 16768 + 11 * i and 16768 + 11 * i + 11 <= (t + 1) * 256
        }
        assert len(J) <= (12 if t == 65 else 25) and len(C) >= (11 if t == 65 else 22)
    assert 32767 * 2 * (11 - 5) > 6144 * 62 + 512
    assert 32767 * 2 * (22 - 14) > 6144 * 77 + 512
    assert q**1024 >= 2**32767
    assert 105 * 687165 + 1835008 + 264 * 14336 + 384 * 224 <= 80300000
    for e, L in ((1, 1252), (8, 1324)):
        assert 2 * (109 * 128 * 22500 + e * 128 * 40000) + schur.bound(128) <= L * 10**6
    assert Q(1, 2**140) + Q(1, 2**144) + Q(1024, 2**160) + Q(220, 2**512) < Q(1, 2**139)
    assert early.eta ** (11 * 2048) * Q(1000000002, 10**9) * early.ex(-Q(".0006")) < 1
    assert early.eta ** (6 * 2048) * Q("1.01") < Q("1.011")


def main():
    from tilttrace import angular

    sharp.check_inputs()
    early.initial()
    angular()
    genc.verify()
    lists()
    for d, M, targets in [
        (0, 0, [1253, 1291, 1321, 1385]),
        (5, 0, [1256, 1294, 1324, 1388]),
        (14, 1, [1290, 1328, 1359, 1424]),
        (42, 6, [1177, 1216, 1248, 1318]),
    ]:
        g = genc.grid(d)
        E = tuple(early.bounds(g, k)[0] * 10**6 for k in range(1, 100)) + (
            Q(230080000),
        )
        L = 1252000000 if d <= 14 else 1324000000
        assert all(x <= y for x, y in itertools.pairwise(E)) and E[-1] >= 230080000
        jobs = [(0, 20, 62, 28), (20, 100, 58, 38)]
        for N, limit in zip((7, 16, 23, 37), targets):
            ans = price(E, M, L, N, jobs)
            print("price", d, M, L, N, float(ans), flush=True)
            assert ans <= Q(limit, 100)
        if d == 14:
            for X, Y in [
                (62, 30),
                (63, 29),
                (64, 29),
                (62, 31),
                (64, 27),
                (65, 27),
                (63, 30),
            ]:
                ans = price(E, M, L, 23, [(0, 18, X, Y), (18, 100, 58, 38)])
                print("options", X, Y, float(ans), flush=True)


if __name__ == "__main__":
    schur.quartet()
    main()
