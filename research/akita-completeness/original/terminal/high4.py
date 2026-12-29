from math import comb, isqrt

from e4 import bigexp

from terminal import F, Q

assert __debug__


def verify():
    d = 341
    G = F("0.993612")
    c = F(21, 4)
    assert (
        128
        * F(comb(128, 31), 2**98) ** 11
        * ((3 + c) / 4) ** 341
        / c**219
        * bigexp(100)
        < Q
    )
    pi = F(314159, 100000)

    def amp(h):
        x = h * pi / 256
        return 1 / (512 * (x - x**3 / 6 + x**5 / 120 - x**7 / 5040))

    assert 2 * sum(amp(h) for h in range(1, 128)) + F(1, 512) < F("1.806")
    u, v, w, P = map(F, [".1612", ".0816", ".0551", "1.806"])
    assert all(amp(h) + amp(128 - h) < x for h, x in enumerate([u, v, w], 1))
    assert 2 * amp(127) < F(".004")
    assert 4 * (amp(1) ** 2 + amp(127) ** 2) < F(".102")
    assert 4 * sum(amp(h) ** 2 for h in range(1, 129)) < F(".17")
    assert amp(122) * 32 < F(1, 14)
    N = 464
    assert F(255, 512) + 2 * u * G**N + P * G ** (4 * d) < F(".52")
    assert F(17, 512) + 2 * u * G**N + P * G ** (4 * d) < F(".054")
    D = F(1, 12) + F(".102") * G**N + F(".17") * G ** (4 * d)
    A = 4 * u**2 * G ** (2 * N)
    B = 8 * u**2 * (G**410 + G ** (4 * N - 410)) / (2 * N - 410) ** 2

    def residual(c):
        j = F(1, 512)
        return (
            2 * j * (P / F(14**11) + F(".004") * G**d + P * G ** (4 * d))
            + j**2
            + P**2 * G ** (16 * (d - c))
            + 4 * w * P * G ** (10 * (d - c))
            + 8 * u * v * G ** (5 * d - 4 * 136)
            + 4 * v**2 * G ** (8 * d - 8 * 136)
        )

    base = D + 127 * A + 126 * residual(197) + residual(239)
    assert base < F(".138") and B < F("0.000000057")
    print("variance base, slope", float(base), float(B))


def sqrt(x):
    return F(isqrt(x * 10**20 // 1) + 1, 10**10)


def upper(x):
    return F(-(-x * 10**12 // 1), 10**12)


def cost(L, K, t, R, n, power=20):
    C, alpha, eta = F("2.5"), F(".6"), F(".1")
    D = 4 * L
    V = F(".138") + F(".000000057") * min(K, 682) * (2 * K - min(K, 682))
    dr = F(2 * K, 65536) * F(85, 4)
    S = D * 128 * F(".52") ** 2
    q = C / (C - 1)
    A = 1 + alpha
    B = 1 + 1 / alpha
    z = 4 * t * C * A * D * dr
    assert z < 1
    raw = A * 12152 * dr / K / (1 - z)
    inc = 4 * t * C * D * dr / (1 - z)
    a = F(1)
    fixed = F(0)
    for i in range(2):
        s = 2 * t * q * a * (n + sqrt(S) * B * (1 - i)) * sqrt(S)
        g = (F(bigexp(s), Q) - 1 - s) / s**2
        x = t * q * a * B * S
        h = F(bigexp(x), Q)
        fixed += B * a * (h - 1) / x * V * 12152 * (1 + eta) / 2
        a = upper(a + 4 * t * q * B * a * a * D * V * (g * h + (h - 1) / (4 * eta)))
    r = F(R, 10**9) * (800 + 224 * F("1.119"))
    p = power * r * raw * F("33.6") * 2 * D / 12152
    assert p < 1
    g = F("33.6") * 14 * (1 + p / (2 * (1 - p)))
    return inc + (a - 1) / B, r * (fixed + g * raw), fixed, raw, g, V


if __name__ == "__main__":
    verify()
    for n in (8000, 9000, 10000):
        print([float(x) for x in cost(200, 1000, F(".0000008"), 97, n)])
    limits = cost(200, 1000, F(".0000008"), 97, 10000)
    assert (
        limits[0] < F(".01242")
        and limits[1] < F("1.375")
        and limits[2] < 7131
        and limits[3] < F("12.694")
    )
    assert cost(200, 1000, F(".0000008"), 97, 8000)[0] < F(".00919")
    assert (
        2
        * sqrt(200)
        * (
            sqrt(2) * 17000 / 256
            + 2 * sqrt(128) * F(".054")
            + 2 * sqrt(128) * F("1.2")
            + 7 * sqrt(32)
            + sqrt(8192)
        )
        < 8000
    )
