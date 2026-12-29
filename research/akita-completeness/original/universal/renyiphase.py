import sys
from pathlib import Path

sys.path.append(str(Path(__file__).resolve().parents[1] / "l3"))
from fractions import Fraction as F
from functools import cache
from math import ceil, comb, exp, isqrt, log

from certificate import P, cos_range, power_up
from earlier import abs_hat
from generaltrace import early, s, schur
from halfpair import images
from linearphase import A, G, M, highlog

assert __debug__
Q = 10**12
D = 10**64
p = F(".246")


def root(x, n):
    scale = Q << max(0, (x.denominator.bit_length() - x.numerator.bit_length()) // n)
    y = ceil(scale * float(x) ** (1 / n)) + 2
    assert (y**n) * x.denominator >= (scale**n) * x.numerator
    return F(y, scale)


def theta(y):
    def f(a):
        return (
            1
            + 2 * sum(F(power_up(ceil(a * P), j * j), P) for j in range(1, 13))
            + 2 * F(power_up(ceil(a * P), 169), P) / (1 - a**27)
        )

    return f(y) ** 32 * f(y * y) ** 96


@cache
def entropy(k):
    t = F(31, 128)
    m0 = (1 - t) ** 2 + t * t / 2
    m1 = t * (1 - t)
    m2 = t * t / 4
    rho = 1 / (2**98 * t**31 * (1 - t) ** 97)
    z = (root(m0 * m0 / (m1 * m1), k) + root(m0 * m2 / (m1 * m1), k)) / 2
    assert z >= 1
    return F(
        ceil(D * root(rho * rho * m0**66 * m1**62, k) * (1 + p * (z - 1)) ** 31), D
    )


def trial(t):
    x = -log(float(G)) * t

    def f(k):
        a = x * (1 + k)

        def q(y):
            return log(1 + 2 * sum(exp(-y * j * j) for j in range(1, 10)))

        return (
            (k * log(float(entropy(k))) if k else -129 * log(2))
            + 32 * q(a)
            + 96 * q(2 * a)
        ) / (1 + k)

    return min(range(181), key=f)


@cache
def kernels(t):
    y = F(power_up(ceil(P * G), t), P)

    def a(z):
        return (
            (1 + 2 * z * y + z * z * (1 + y**4) / 2) ** 32
            * (1 + 2 * z * y * y + z * z * (1 + y**8) / 2) ** 96
            / (z**62 * 2**196)
        )

    x = float(y)

    def raw(j):
        z = j / 100
        return (
            32 * log(1 + 2 * z * x + z * z * (1 + x**4) / 2)
            + 96 * log(1 + 2 * z * x * x + z * z * (1 + x**8) / 2)
            - 62 * log(z)
        )

    z = F(min(range(31, 84), key=raw), 100)
    c = 1 + p * p * ((y**4 + y**-4) / 2 - 1)
    e = 1 + 2 * p * (1 / y - 1) + p * p * ((y**-4 + 1) / 2 - 2 / y + 1)
    h1 = root(min(1, a(z), y**124 * c**96 * e**32), 2 * t)
    k = trial(t)
    b = theta(F(power_up(ceil(y * P), k + 1), P))
    h2 = root(b * entropy(k) ** k if k else b / 2**129, 2 * t * (k + 1))
    return h1, min(1, h2)


@cache
def phases(T, n, N=336):
    t = F(ceil(T * Q), Q * N)
    q = F(13, 1000)
    c = F(1, 1000)
    y = (
        1
        + q * t * t / 2
        + c * t**4 / 24
        + early.ex(t)
        - 1
        - t
        - t * t / 2
        - t**3 / 6
        - t**4 / 24
    )
    m = (1 - q) * t * t / 2 + t**3 / 6 + (1 - c) * t**4 / 24
    d = 10**20
    Y = ceil(d * y)
    total = Y**N
    for j in range(1, N + 1):
        a, b = kernels(j)
        z = ceil(d * (t * a**n + m * b**n))
        total += comb(N, j) * Y ** (N - j) * z**j
    return early.logup(max(1, F(total, d**N)))


@cache
def checkscore():
    f = [
        480 * ((k + 8) % 16) - 3600 + 30 * ((k + 136) % 256) - 3825 for k in range(256)
    ]
    assert sum(f) == 0 and max(f) == 7425
    hats = [ceil(D * abs_hat(f, k) / 512) for k in range(256)]
    sq = [F(sum(hats[j] * hats[k - j] for j in range(256)), D * D) for k in range(256)]

    def attenuation(k):
        h = min(k % 128, 128 - k % 128)
        if k == 128:
            return 0
        if h >= 8:
            return F(".64") ** 155
        if k > 64 and k < 192:
            return F(1, 15**5)
        return F(power_up(ceil(P * G), 180 * h * h), P)

    assert sum(x * attenuation(i) for i, x in enumerate(sq)) < 49
    assert sum(F(x, D) * attenuation(i) for i, x in enumerate(hats)) < 2
    assert (1 + F(cos_range(64)[1], P)) / (1 - F(cos_range(64)[1], P)) <= (
        F("5.37") * 15 / 16
    ) ** 2
    assert max(abs_hat([1] * 16, j) - G ** (j * j) for j in range(1, 17)) <= 0
    assert (
        F("1.05")
        * F("1.01")
        * F("1.000000005")
        * early.eta ** (61 * 2048)
        * early.ex(F("-.07"))
        < 1
    )
    assert 3 * F(".013") ** 2 < F(".001")


@cache
def weights():
    g = [F(0)] * 128
    coeff = F("3.5") * F(5, 8) * (4 * F(5, 8) + F("1.05") + 4 + F(".53") * 272 / 512)
    coeff /= (6 * F(5, 8) ** 2 + F("1.05") ** 2 + 4 + F(".53") ** 2) * 10**6
    m = [1] * 16 + [2] * 48 + [1] * 16
    err = 0
    for i in range(128):
        lo = sum(x * cos_range(4 * (i - j))[0] for j, x in enumerate(m))
        hi = sum(x * cos_range(4 * (i - j))[1] for j, x in enumerate(m))
        weight = -coeff * lo / (2 * P)
        err = max(err, coeff * (hi - lo) / (2 * P))
        a = 4 * (i % 16)
        j = i // 16 % 4
        if not j:
            g[a + i // 64 * 64] += weight
        elif i < 64:
            g[a + j] += weight
            g[a + 68 - j] += weight
        else:
            g[a + 64 + j] += weight
            g[a + 4 - j] -= weight
    v = [abs(x) + 2 * err for x in g]
    assert sum(v) <= A and all(x <= M * (1 + (i % 4 != 0)) for i, x in enumerate(v))
    return tuple(v)


@cache
def scores(L):
    g = weights()
    v = [s * (1 + (j % 4 != 0)) for j in range(128)]
    b = [
        F(
            isqrt(ceil(D * D * ((L * h + x * 16 / 15) ** 2 + (F("5.37") * x) ** 2)))
            + 1,
            D,
        )
        for h, x in zip(g, v)
    ]
    a = sum(b)
    b2 = sum(x * x for x in b)
    z = max(sum(x for j, x in enumerate(b) if (j + k) % 64 < 16) for k in range(64))
    c = sum(F("14.51") * L * h + 85 * x for h, x in zip(g, v)) + 2 * a

    def U(j):
        return F(power_up(ceil(P * G), j), P)

    def K(h, u):
        return (
            2048
            * u
            * (a * U(310 * h * h) + F(155, 130) * z * (U(180 * h * h) - U(310 * h * h)))
        )

    t = K(1, F("2.388"))
    err = (
        K(2, F("1.224"))
        + K(3, F(".827"))
        + 1024 * a * 41 * (U(16 * 155) + F(1, 15**5) + F(".64") ** 155)
    )
    assert 2048 * F("2.388") * max(b) * U(180) <= F(".026") * t
    return a, b2, c, t, err


def cov(w, L):
    a, b2, c, t, err = scores(L)
    k = 1024 * (early.ex(c / w) - 1 - c / w) / (c * c)
    z = k * a * a / F("1.265")
    assert z <= 6
    return w * (
        k * ((49 + F(".144") + F(".75")) * b2 + F(".000008") * a**2) + F(".511") * z
    ) + err, t


def branch(L, m, x, y, z, second):
    w, h, r = F(x, 100), F(y, 100), F(z, 100)
    u = 1 - w - h
    assert 0 < r <= w and (u > 0 if second else u == 0)
    fixed = s * (1024 * 9632 + 4816 * (1904 + 240) + 224 * 192 + 56 * 496) - F("104.64")
    b, K = cov(w, L)
    low = b + r * (
        F(".07") + F(22 * phases(K / r, m + 3) + 42 * phases(K / r, m + 4), 64)
    )
    return (
        fixed
        + F(".013")
        + schur.opening(s)
        + low
        + highlog(0, w, h, r)
        + (u * images(2 * s / u, 7) if u else 0)
    )


if __name__ == "__main__":
    checkscore()
    for L, m, A0, A1, limit in (
        ("0", 0, (40, 60, 24), (36, 52, 16), 756),
        ("0", 1, (40, 60, 24), (36, 52, 16), 703),
        ("0", 8, (40, 60, 20), (36, 52, 16), 581),
        ("1.8", 2, (52, 48, 28), (48, 44, 20), 1243),
        ("3.3", 6, (68, 32, 24), (60, 32, 20), 1282),
        ("3.7", 8, (68, 32, 24), (62, 30, 20), 1272),
        ("3.5", 8, (68, 32, 24), (60, 32, 20), 1193),
        ("3.5", 7, (68, 32, 24), (60, 32, 20), 1260),
        ("3.5", 6, (68, 32, 24), (60, 32, 20), 1366),
        ("3", 5, (64, 36, 24), (56, 36, 20), 1285),
        ("2.5", 4, (60, 40, 24), (52, 40, 20), 1224),
        ("2", 3, (56, 44, 28), (52, 40, 20), 1164),
        ("1.5", 1, (52, 48, 28), (48, 44, 20), 1278),
        ("1.2", 0, (48, 52, 28), (44, 48, 20), 1305),
    ):
        a = branch(F(L), m, *A0, False)
        b = branch(F(L), m, *A1, True)
        assert (a + b) / 2 <= F(limit, 100)
        print(L, m, float(a), float(b), float((a + b) / 2), flush=True)
