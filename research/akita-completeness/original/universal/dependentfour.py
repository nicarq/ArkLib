from functools import cache
from itertools import pairwise
from math import ceil

import donorrange
import openingrates
import splitphase
import wideproject
from activity import (
    B,
    F,
    cov,
    ex,
    grid,
    hblocks,
    hconst,
    images,
    logup,
    m2,
    phi,
    s,
    schur,
    scores,
    suffix,
    up,
)
from fourrates import trials
from rawlinear import root

assert __debug__
mu = F(".33272")
error = F(".21798")
raw = F(".09146")
trace = F(".16567")
norm = F(".017142")
g = F(85, 4) * 16 * 128 * B / 1024


@cache
def projection(t, n, v, r=0, H=0):
    T = raw * F(16 * n + 27, 1067)
    N = mu + T
    A = root(error * N)
    opts = []
    for j in range(8, 71):
        f = F(j, 100)
        if norm * t >= 1 - f or t > 19 * f:
            continue
        K = t / (1 - f - norm * t)
        if H:
            d = r * H / (v * (1 - f))
            z = 1 + 2 * T * d
            if d > K or z <= 2 * T * K:
                continue
            inc = (1 - f) * (
                K * (trace + (error + N / z**2 + 2 * A / z) / (1 - 2 * T * K / z))
                - N * d / z
            )
        else:
            d = 2 * K * T * (1 - f) * v / (1 - f * v)
            if d >= 1:
                continue
            inc = (1 - f) * K * (trace + (error + N + 2 * A) / (1 - d))
        omitted = wideproject.price(F(ceil(16 * t / f), 16))
        opts.append(inc + f * omitted)
    assert opts
    return up(min(opts))


@cache
def donor(w, E, T, mixed):
    donorrange.check(E)
    A, _, C, K, _ = scores(E)
    z = 1024 * (ex(C / w) - 1 - C / w) * A**2 / (C * C * F("1.265"))
    assert 0 < z < 6
    r = F(ceil(1000 * K * donorrange.fraction / T), 1000)
    assert 0 < r < w and K * donorrange.fraction <= T * r
    extra = K / donorrange.power
    low, _ = cov(w, E)
    low += extra * donorrange.charge
    if mixed:
        low += F(".069") * w * z
    return r, extra + w * z / (8 if mixed else 6), low


def pure(L, E, T, n):
    w = F(".9")
    r, c, low = donor(w, E, T, False)
    assert c < 1
    v = 1 - r
    t = F(".2625") * L**2 / 2
    mean = 5 * t * m2 / (1 - c)
    fluct = 5 * L**2 * 31 * g / (2 * (1 - w))
    a = t / v**2
    partial = t / (v * (v + r * F(43, 64)))
    response = t / (v * (v + r * F(42, 64)))
    price = openingrates.shared(n, r, v, t / v, a, partial)
    base = (
        low
        + mean
        + fluct
        + F(".013")
        + r * (F(".071") + splitphase.price(T, n))
        + price
    )
    rem = (9 * partial + (min(112, 2 * n) + 9) * a) / 16
    return base + v * (
        F(".05")
        + suffix(a * F(13, 16))
        + grid(a * F(10, 16))
        + F(".25") * a
        + projection(response, n, v)
        + grid(rem)
    )


@cache
def fixed(i):
    u = F(4 * i, 100)
    x = (
        s * (1024 * 9632 + 4816 * (1904 + 240) + 224 * 192 + 56 * 496)
        - F("104.64")
        + F(".013")
        + schur.opening(s)
    )
    if i:
        x += u * images(2 * s / u, 7)
    return x


def matrix(v, h, f, P, Z, D, lo, hi, n):
    d = max(0, 60 - n)
    y = F("42.5") * s * 19220 / (F(".03") * h)
    e = F(".525") * s * (990000000 - 5760000 * d) / v
    q = F(".525") * s * openingrates.cap(n) / v
    total = F(0)
    for k, (hz, lz) in enumerate(hblocks(n), 1):
        if not lo < k <= hi:
            continue
        p = F(".525") * s * (lz + 112 * hz + 550196640) / v
        b = max(51500, ceil(y + p * (1 + 1 / Z) + q * (1 + 1 / P) + e * (1 + 1 / D)))
        assert b > y + p + q + e
        E = 152712000 + hz - 458752 * (65 - n) - 687165 * d
        m = s * (
            F(224 * 1024 * hconst(b), b)
            + (F("21.25") * 12152 * 5120 + F("58.8") * E * phi((p + q + e) / (b - y)))
            / (b - y)
        )
        delta = m / (f * v) + min(0, F("1.694") - k)
        total += ex(delta / 64) ** 64
    return up(f * (logup(max(1, total * ex(F(80, 64)) ** 64)) - 80))


def parameters(key, i, n):
    k = min(b for b in (35, 45, 55, 65) if b >= n)
    T, args = trials[key, i, k]
    if key == 20 and k > 35:
        T0, prev = trials[key, i, k - 10]
        assert T0 == T
        args = [
            [
                round(F(a * (k - n) + b * (n - k + 10), 10))
                for a, b in zip(x, y, strict=True)
            ]
            for x, y in zip(prev, args, strict=True)
        ]
    return T, args


def cost(key, i, n):
    L = F(20 if key == 32 else key, 10)
    E = F(key, 10)
    T, args = parameters(key, i, n) if key else (95, [])
    w = F(80 - 3 * i, 100)
    u = F(4 * i, 100)
    h = 1 - u - w
    r, c, low = donor(w, E, T, key == 32)
    v = 1 - u - r
    a = r - c
    assert h > 0 and a > 0
    t = F(".2625") * L**2 / 2
    linear = 5 * L**2 * 31 * g / (2 * h * F(".97"))
    base = (
        fixed(i)
        + low
        + linear
        + v * F(".05")
        + r * (F(".071") + splitphase.price(T, n))
    )
    if not key:
        b = F(20, 3)
        return base + v * matrix(v, h, F(".12"), b, b, b, 0, 110, n)
    H = F(".53") * L**2
    W = raw * F(16 * n + 27, 1067)
    assert 2 * H * W < 1
    x = min(F("1.335"), F(".258") * L**2) * (n - 1) / 64
    base += r * (H * (mu + W) / (1 - 2 * H * W) + openingrates.phase(n, x))
    total = 0
    rho = v / (v + a * (1 + F(args[0][2], 100)))
    for row, (lo, hi) in zip(args, pairwise([0, 12, 24, 48, 80, 110]), strict=True):
        P, Z, D, f = [F(j, 100) for j in row]
        assert min(P, Z, D, f) > 0 and f < 1
        to = t * (1 + P) / v**2
        to15 = t * (1 + P) / (v * (v + r * F(43, 64) * (1 + P)))
        tz = t * (1 + Z) / (v * (v + r * F(42, 64) * (1 + Z)))
        td = t * (1 + D) / v**2
        rate = t * ((1 + D) * rho**2 / v**2 + (1 - rho) ** 2 / (v * a))
        rem = (9 * to15 + (min(112, 2 * n) + 9) * td) / 16
        assert grid(2 * rem) < 60
        bill = 5 * m2 * rate + grid(F(10, 16) * td) + grid(rem) + suffix(F(13, 16) * td)
        bill += openingrates.adaptive(v, t, P, x, r, n) + F(".25") * to
        bill += (1 - f) * projection(tz / (1 - f), n, v * (1 - f), r, H)
        high = matrix(v, h, f, P, Z, D, lo, hi, n)
        total += ex((bill + high) / 32) ** 32
    return base + v * logup(total)


def verify():
    assert 384 * 7 * 818745 == 4 * 550196640
    assert (
        3712 * 224 * F("50.191")
        + 384 * 2 * 14336
        + root(F(110 * 31 * 3712 * 416 * 128**2, 2))
        < 59312000
    )
    assert (14 * ex(F(".013")) + 6 * F("1.001")) * ex(-F(109, 64)) ** 64 + F(
        1, 2**249
    ) < F(1, 2**150)
    for ell, e, T, cap in [
        (28, 280, 110, "15.05"),
        (30, 300, 110, "16.81"),
        (32, 320, 135, "19.51"),
        (33, 330, 135, "21.86"),
        (34, 340, 135, "24.56"),
        (35, 350, 135, "27.56"),
        (36, 360, 135, "30.86"),
        (26, 416, 110, "20.64"),
        (30, 480, 135, "26.47"),
    ]:
        x, n = max((pure(F(ell, 10), F(e, 100), T, n), n) for n in range(24, 66))
        print(ell, e, n, float(x), cap, flush=True)
        assert x < F(cap)
    for key, cap in [
        (20, "15.20"),
        (0, "7.03"),
        (15, "11.95"),
        (18, "13.79"),
        (22, "17.47"),
        (23, "19.29"),
        (32, "20.39"),
    ]:
        x, n = max((sum(cost(key, i, n) for i in [0, 1]) / 2, n) for n in range(24, 66))
        print(key, n, float(x), cap, flush=True)
        assert x < F(cap)


if __name__ == "__main__":
    verify()
