import sys
from fractions import Fraction as F
from functools import cache
from math import ceil, factorial, isqrt
from pathlib import Path

base = Path(__file__).resolve().parents[1]
sys.path.extend(str(base / folder) for folder in ("l3", "terminal", "universal"))

from certificate import P, cos_range, power_up, sin_range
from earlytrace import eta, ex, q
from maskaverage import B, m2, weights

assert __debug__
op = F(".001446")
a = F(".2625")
N = 64
R = 10**16


def up(x):
    return F(ceil(x * R), R)


def root(x):
    return F(isqrt(ceil(x * R**2)) + 1, R)


def powup(x, j):
    return F(power_up(ceil(P * x), j), P)


def logup(x):
    assert x >= 1
    lo, hi = 0, 10**9
    while hi - lo > 1:
        m = (lo + hi) // 2
        if ex(-F(m, 64 * 10**6)) ** 64 * x <= 1:
            hi = m
        else:
            lo = m
    assert ex(-F(hi, 64 * 10**6)) ** 64 * x <= 1
    return F(hi, 10**6)


def angular():
    g = [F(0)] * 128
    err = 0
    coeff = F("3.5") * F(5, 8) * (4 * F(5, 8) + F("1.05") + 4 + F(".53") * 272 / 512)
    coeff /= (6 * F(5, 8) ** 2 + F("1.05") ** 2 + 4 + F(".53") ** 2) * 10**6
    m = [1] * 16 + [2] * 48 + [1] * 16
    for i in range(128):
        lo = sum(x * cos_range(4 * (i - j))[0] for j, x in enumerate(m))
        hi = sum(x * cos_range(4 * (i - j))[1] for j, x in enumerate(m))
        weight = -coeff * lo / (2 * P)
        err = max(err, coeff * (hi - lo) / (2 * P))
        u = 4 * (i % 16)
        j = i // 16 % 4
        if not j:
            g[u + i // 64 * 64] += weight
        elif i < 64:
            g[u + j] += weight
            g[u + 68 - j] += weight
        else:
            g[u + 64 + j] += weight
            g[u + 4 - j] -= weight
    assert weights() <= m2
    assert sum((abs(x) + 2 * err) ** 2 for x in g) <= B
    for k in range(1, 128, 2):

        def ev(f, k=k):
            return (
                abs(sum(x * f(4 * i * k)[0] for i, x in enumerate(g)) / P)
                + 256 * err
                + sum(
                    abs(x) * (f(4 * i * k)[1] - f(4 * i * k)[0])
                    for i, x in enumerate(g)
                )
                / P
            )

        assert 16 * (ev(cos_range) ** 2 + ev(sin_range) ** 2) <= op


def average():
    from center import char

    powers = []
    for h in [1, 2, 3]:
        g = 1
        for k in (2, 4, 8):
            g *= F(cos_range(k * h)[0], P)
        si = F(sin_range(2 * h)[1], P)
        sl = F(sin_range(2 * h)[0], P)
        e = (
            F(sin_range(8 * h)[1], 2 * cos_range(8 * h)[0])
            + F(4, 7) * ((1 + F(31416 * h, 2560000)) / g - 1) / 8
        ) / (1 - 1 / (8 * g)) + (1 / (8 * g)) ** 10
        r = (root(1 - F(48, 49) * sl**2) + 2 * si * e) * F(
            cos_range(2 * h)[1] * cos_range(4 * h)[1], P**2
        )
        assert r >= g
        powers.append(
            (3 * powup(char(h), 1364) + powup(char(h), 852) * powup(r, 512)) / 4
        )
    for h in range(4, 129):
        powers.append(powup(char(h), 341))

    def middle(h):
        return F(P, 32 * sin_range(2 * h)[0]) if h % 16 else 0

    def low(h):
        return F(P, 2 * sin_range(2 * h)[0]) if not h % 16 else 0

    assert 2 * sum(p * middle(h) for h, p in enumerate(powers, 1)) <= F(".827")
    assert 2 * sum(p * low(h) for h, p in enumerate(powers, 1)) <= F(".0001")
    for c in range(256):
        planes = [
            8 * (256 * b + c - 16768) % 11
            for b in range(65 + (c < 128), 109 + (c < 128))
        ]
        assert sorted(planes) == [j for j in range(11) for _ in range(4)]
        assert sum(i >= 3 for i in planes) == 32
    mu = 0
    rem = 0
    for r in range(12):
        cells = [
            j for j in range(64 * r, 64 * (r + 1)) if j // 3 not in range(129, 141)
        ]
        p = F(len(cells), 64)
        assert p == (F(7, 16) if r == 6 else 1)
        assert len({j // 3 for j in cells}) <= 23 * p
        l, m, h = [sum(j % 3 == k for j in cells) for k in range(3)]
        mu += m2 * ((l + m - F(17 * h, 256)) / 64) ** 2 / p
        rem += (
            op
            * 224
            * ((F(".827") * (m + F(h, 16)) + F(".0001") * (l + F(h, 256))) / 64) ** 2
            / p
        )
    assert rem < F(".319") and mu < F(".345")
    E = (66 * 16 + F(44, 4)) * 256 * 2048 * F(7, 4)
    assert a * 128 * E * 23 * op / (16 * 64**2 * 256**2) <= F(".255")
    assert a * 128 * 110 * 12 * 2048 * 28 * 12 * op / (16 * 64**2 * 256**2) <= F(
        ".01028"
    )
    assert F(62 * 103, 16 * 64**2) * 23 * 16 * 128 * B < F(".0081")
    assert F(62 * 103, 16 * 64**2) * 23 * 12 * 16 * 224 * B < F(".17")


def residue():
    m = 43
    D = 1536
    assert (
        max(
            sum(
                16
                for b in range(66, 109)
                for j in range(8)
                if (8 * (256 * b + c - 16768) + j) % 11 >= 8
            )
            for c in range(11)
        )
        <= D
    )

    def x(h):
        return ex(-F(".00149") * N * min(120, (abs((h + 128) % 256 - 128)) ** 2))

    fees = [F(".281"), F(".029"), F(".0004")] + [F(".000005")] * 125
    for h, p in enumerate(fees, 1):
        if h <= 2:
            v = max(x(h), root((1 + x(2 * h)) / 2))
            assert v ** (31 * m - D) * (F(".754") * v + F(".246")) ** D <= p**N
        else:
            t = F(1, 4)
            y = 1 + 4 * t * x(h) + 2 * t * t * (1 + x(2 * h))
            assert y ** (128 * m - D) * (1 + 2 * t) ** (2 * D) <= (2**129 * t**31) ** (
                2 * m
            ) * p ** (2 * N), h
    z = (
        2 * sum(fees[h - 1] * F(P, 32 * sin_range(2 * h)[0]) for h in (1, 2, 3))
        + 16 * root(43) * fees[3]
    )
    assert z <= F("1.52")
    assert 1 + 2 * sum(fees) <= F("1.63")


@cache
def omitted():
    coeff = [1, F("1.52")]
    for j in range(2, N + 1):
        coeff.append(
            F("1.63")
            * sum(abs(x + y - 15) ** j for x in range(16) for y in range(16))
            / 256
            / factorial(j)
        )
    D = 10**180

    def prod(u, v):
        return [
            -(-sum(u[j] * v[k - j] for j in range(k + 1)) // D) for k in range(N + 1)
        ]

    def factor(w, p):
        assert p % 3 == 0
        x = root(16 * w * B) / 8
        f = [ceil(D * c * x**j) for j, c in enumerate(coeff)]
        t = [D] + [0] * N
        while p:
            if p % 2:
                t = prod(t, f)
            f = prod(f, f)
            p //= 2
        return t

    cen = F(".102")
    assert root(m2) * F(24, 64) < cen
    t = [ceil(D * cen**i / factorial(i)) for i in range(N + 1)]
    for w, j in ((1, 48), (2, 144)):
        t = prod(t, factor(w, j))
    return [F(t[i] * factorial(i), D) for i in range(N + 1)]


@cache
def polynomial(t):
    y = omitted()
    cap = F("1.74")
    assert root(224 * op) * 16 * 12 / 64 <= cap
    return (
        sum(t**j * y[2 * j] / factorial(j) for j in range(N // 2))
        + y[-1] * ex(t * cap**2 / 8) ** 8 / cap**N
    )


@cache
def polynomial_log(t):
    return logup(polynomial(t))


@cache
def part(t):
    K = t / (1 - 2 * t * F(".0081"))
    assert K > 0
    T = F(".255")
    return K * F(".17") + min(
        K * (F(".319") / (1 - p) + F(".600") / (p - K * T))
        for p in (F(j, 100) for j in range(1, 100))
        if p > K * T
    )


@cache
def p_invalid(t):
    return (2 * F(".0081") + F(".255") * 100 / 99) * t >= 1


@cache
def zprice(t):
    results = []
    for j in range(11, 51, 2):
        f = F(j, 100)
        y = t / (f * F(9, 16))
        for g in (F(i, 100) for i in range(38, 85, 4)):
            for theta in [g]:
                tilt = F(ceil(4 * y / g / theta), 4)
                if (
                    p_invalid(t / (1 - f))
                    or tilt >= 25
                    or (1 - g) * (1 - theta) <= y * F(".01028")
                ):
                    continue
                u = y * F(".01028") / ((1 - g) * (1 - theta) - y * F(".01028"))
                results.append(
                    (1 - f) * part(t / (1 - f))
                    + f * (g * polynomial_log(tilt) + (1 - g) * u)
                )
    return up(min(results))


@cache
def grid(t):
    v = F(85, 4) * 16 * 128 * B / 64
    assert 2 * t * v < 1
    return t * (m2 + 2 * v) / (1 - 2 * t * v) + F(99 * 1024, q)


@cache
def opening(t, n=110):
    mass = [1]
    for _ in range(32):
        mass = [sum(mass[max(0, i - 15) : i + 1]) for i in range(len(mass) + 15)]
    h = t * op * 224 * n / 32
    val = (
        eta**4
        * sum(p * ex(h * F(i - 256, 32) ** 2 / 8) ** 8 for i, p in enumerate(mass))
        / 16**32
        + F(11, q**4) * ex(h * 8) ** 8
    )
    assert val >= ex(h / 64)
    return logup(val)


def suffix(t):
    pp = 104 * 8 + 384 + 160 * F(1, 2)
    u = op * F(85, 2) * 160 / 832**2
    assert 2 * t * u < 1
    y = root(op * 224) * pp / 832 + 3 * root(32 * B) / 832
    return t * (y**2 + 128 * u) / (1 - 2 * t * u) + F(99 * 2560, q)


def solo(L):
    t = a * L**2 / 2
    tc = F(9, 10)
    return (
        tc * zprice(t / tc)
        + (1 - tc) * grid(t * F(65, 8) / (1 - tc))
        + grid(t * F(45, 8))
        + suffix(t * F(13, 16))
        + opening(t)
        + F(".059")
    )


if __name__ == "__main__":
    angular()
    average()
    residue()
    for k in [100, 125, 140, 150, 155, 160, 165, 170, 180, 190, 200]:
        print(k, float(solo(F(k, 100))), flush=True)
