from functools import cache
from math import comb, isqrt, log

from classes4 import fee, probability
from e4 import P, bigexp, cosine, lexp
from rare4 import angular, dcost, moment_proof, pos, to

from terminal import F, Q, ceil, density, explow, mgf, mul, powup, product

assert __debug__
SCHEDULE = [
    (12000, 7200, 5, "7.1", [(822, 19, 36, 1393), (600, 18, 34, 1027)]),
    (12500, 7850, 6, "13.0", [(963, 20, 38, 1619), (764, 19, 36, 1277)]),
    (13000, 8850, 6, "20.8", [(1163, 20, 38, 2007), (990, 19, 36, 1709)]),
    (13800, 10500, 8, "33.9", [(1476, 20, 38, 2523), (1355, 20, 38, 2279)]),
    (15000, 12500, 8, "48.1", [(1788, 20, 40, 3198), (1704, 20, 38, 3031)]),
    (19220, 19220, None, None, None),
]


def trace(X, n, L, i, j, b):
    a = F(i, 1000)
    t = F(j, 1000)
    M = 961 * n
    H = 128 * 31 * n - M
    R = F(X * 12152 * n * 128, 1664) - M * M - L * H - b * b
    assert R > 0 and a * 48 < 1 and t * 24 < 1
    g = (1 - a * 48) ** (-n)
    r = F(isqrt(to(g * P**2)) + 1, P) * F(pos(-a * b), Q)
    disc = (t * L) ** 2 + 4
    z = F(isqrt(to(disc * P * P)) + 1, P)
    y = (t * L + 2 + z) / (2 * t)
    v = y * (y - L) * F(pos(-t * y + F(1, P)), Q) * (1 - t * 24) ** (-n)
    return F(comb(128, 31), 2**98) ** n * (r + 126 * v / R)


@cache
def rare():
    moment_proof()
    assert sum(F(P, 2 * cosine(16 - min(i, 32 - i))[0]) for i in range(1, 32)) < 37
    assert 37 * 3 * 114688 * 5952 * F(638, 1000) ** 93 < 1
    assert comb(126, 31) < 2**98 <= comb(126, 31) + comb(123, 30)
    assert 2 * F(97, 10**9) * 24000000 * 372 < 42**2
    assert 100000 * Q < 720 * explow(F(31415, 10000) ** 2 / 2)
    r = F(720, 100000)
    assert (1 - 2 * r / (1 - r)) ** 2 - 3 * F(Q, explow(64)) > F(Q, explow(F(31, 1000)))
    for D, Dt, k, rate, params in SCHEDULE[:-1]:
        t = F(k, 100)
        p = (
            dcost(D, t, angular(t))
            + trace(Dt, 4, *params[0])
            + 2 * trace(Dt, 5, *params[1])
        )
        print("rare", D, Dt, "rate", -log(float(p)))
        assert p * bigexp(F(rate)) < Q
    assert 4 * probability(2) * bigexp(F(24)) < Q**2
    assert 4 * powup(probability(2), 3) * bigexp(F(74)) < Q**2
    assert 40 * 4 * powup(probability(5), 3) * bigexp(F(101)) < Q**2


def proj(n):
    p = F(638, 1000) ** 2

    def b(d):
        return sum(
            comb(n - 2 * d, k) * (1 - p) ** k * p ** (n - 2 * d - k)
            for k in range(3 - d)
        )

    return F(isqrt(to(3 * max(b(d) for d in range(3)) * P**2)) + 1, P)


@cache
def low(c):
    st, i, j, n, K = [
        (200, 1, 1, 48, 600),
        (200, 1, 6, 28, 1100),
        (160, 4, 6, 20, 2500),
    ][c]
    lag = F(1, 4) + 37**2 * proj(24) if not c else F(31, 2) ** 2
    assert 2 * F(31, 2) ** 2 + 2 * lag + 224 * (F(1, 4) + 37**2 * proj(n)) <= K
    C = fee(st, (i, j))
    D = fee(st, (i, i, j, j))
    assert C >= D
    return st, K, mul(powup(C, 64), powup(D, 448))


@cache
def logupper(z):
    v = F(ceil(lexp(z) * 10**6) + 2, 10**6)
    assert z < explow(v)
    return v


@cache
def row(c, idx, st, g, kind):
    D, Dt, *_ = SCHEDULE[idx]
    r = max(F([0, 24, 74][c]), F(SCHEDULE[idx - 1][3]) if idx else F(0))
    s = F(st, 10**7)
    us, K, extra = low(c)
    u = F(us, 10**6)
    a = s / u
    g = F(g, 100)
    b = 1 - a - g
    phi = s / 1024
    H = 135
    strength = phi * (1 + F(1, 2 * H))
    y = 2 * phi / g
    roll = F(31, 2) * 528 * 224
    j = g * K * (F(bigexp(y * roll), Q) - 1 - y * roll) / roll**2
    v = strength * F(85, 4) / b
    assert b > 0 and 2 * v * D < 1
    td = strength * (1 + v * Dt / (1 - 2 * v * D)) + j
    t = strength / (1 - 2 * v * D) + j
    fixed = phi * 114688 * H / 2 + 2 * phi + td * 619752000 + t * 603000000
    inside = product(
        [
            extra,
            bigexp(F("2.84") if us == 200 else F("7.89")),
            powup(ceil(Q * density), 12 * 128),
        ]
    )
    outside = product([40 * Q, powup(ceil(Q * density), (300 + 96) * 128 + 1536)])
    for w, n in [(1, 32), (2, 96)]:

        def grid(x):
            return mul(powup(mgf(x, range(-16, 16)), 6), mgf(x, [0, 1, 1, 2]))

        inside = product(
            [
                inside,
                powup(grid(w * u), 12 * n),
                powup(mgf(w * u * F(1025, 1024), range(-16, 16)), 512 * n),
            ]
        )
        outside = product(
            [outside, powup(grid(w * s), 96 * n), powup(mgf(w * s, [0, 1]), 192 * n)]
        )
    T, h = [(97, 100), (94, 140), (90, 165), (84, 185)][kind]
    T = F(T, 10**9)
    h = F(h, 100)
    assert t <= T, (kind, float(t), float(T))
    return fixed + a * logupper(inside) + logupper(outside) - s * 25033103 - r * (
        1 - 1 / h
    ), t / T


TABLE = [
    (0, 0, 890, 9, 0),
    (0, 1, 864, 9, 1),
    (0, 2, 861, 9, 1),
    (0, 3, 827, 8, 2),
    (0, 4, 821, 8, 2),
    (0, 5, 757, 8, 3),
    (1, 3, 824, 10, 2),
    (1, 4, 818, 10, 2),
    (1, 5, 755, 9, 3),
    (2, 5, 735, 10, 3),
]


def combine(limits, show=False):
    total = pos(F(-101))
    for data in TABLE:
        base, q = row(*data)
        x = base + q * F(limits[data[-1]])
        total += pos(x)
        if show:
            print(
                data,
                "const",
                float(base),
                "q",
                float(q),
                "exponent",
                round(-float(x), 5),
            )
    return total


if __name__ == "__main__":
    rare()
    assert Q * 2**138 < explow(96)
    total = combine(["8.8", "7.75", "5.90", "4.0"], True)
    assert total * bigexp(F("96.33")) < Q**2
    print("overall", log(Q) - log(total))
