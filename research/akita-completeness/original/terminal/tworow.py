from fractions import Fraction as F
from math import comb, isqrt, log

from e4 import P, bigexp, cosine
from law import Q as q
from signgrid import characteristic, level, price, signs
from tilted4 import clip, full, g, ranks, rho, up

from terminal import Q, density, explow, mgf, powup, product

assert __debug__
tilt = F(9, 10)
cut = F(35, 1000)
odd = F(655, 1000)
nextbit = F(433, 1000)
grade = 99


def signed_tail():
    def runs(x):
        return comb(256, x) * comb(30, x - 1)

    count = sum(runs(i) * runs(j) for i in range(1, 11) for j in range(1, 12 - i))
    tail = F(254 * count, 2**258)
    assert tail * bigexp(100) < Q
    return tail


def rounding():
    def value(i):
        return cut + (1 - cut) * characteristic(i, 0)

    def budget(i):
        return odd if i % 2 else nextbit if level(i) == 1 else F(1)

    for i in range(32):
        assert value(i) <= budget(i) ** 2
        for j in range(32):
            assert value(i + j) * value(i - j) <= (budget(i) * budget(j)) ** 2
    assert 3 < (50 * cut) ** 2 and 1 < 36 * cut and odd**2 < nextbit

    def coeff(i):
        return F(isqrt(10**20 * P // (2 * (P - cosine(2 * i)[1]))) + 1, 10**10)

    assert sum(coeff(i) for i in range(1, 32, 2)) < 22
    assert sum(coeff(i) for i in range(1, 32)) < 37
    assert 6 * 114688 * 37 * 5952 * odd**62 < 1
    fee = F(1, 4) + 22**2 * 50 * nextbit**12 + 37**2 * 50 * odd**62
    assert 2 * F(31, 2) ** 2 + 224 * fee + 31 * 4 < 900


def raw(step, k, d):
    u = F(step, 10**6)
    phi = tilt * u / 1024
    p = phi * (1 + F(1, 270))
    assert 2 * p / tilt * 124 * 528 < rho
    rad = (rho - 2 * p / tilt * 124 * 528) ** 2 / (4 * p / tilt * 248)
    assert 2 * 307200 * 10**3 * Q < explow(rad)
    B = F(31, 2) * 528 * 224
    y = 2 * phi / (1 - tilt)
    j = (1 - tilt) * k * (F(bigexp(y * B), Q) - 1 - y * B) / B**2
    v = p * F(85, 4) / tilt
    D = 4 * 31**2 * d
    assert 2 * v * D < 1
    trace = p * (1 + v * D / (1 - 2 * v * D)) + j
    t = p / (1 - 2 * v * D) + j
    return t, trace


def low(step):
    return product(
        [
            powup(mgf(F(step * 1025 * w, 10**6 * 1024), range(-16, 16)), n)
            for w, n in [(1, 32), (2, 96)]
        ]
    )


def error():
    return (
        40 * (signed_tail() + 2 * F(Q, explow(grade)))
        + F(1, 2**155)
        + F(4 * comb(9, 2), q * q)
    )


def check(step, T, L):
    u = F(step, 10**6)
    s = tilt * u
    phi = s / 1024
    t, td = raw(step, 900, 2)
    shift = F(T, 10**9)
    assert phi < t <= shift
    for w in (1, 2):
        assert (density * g(8 * w * u, True) / g(4 * w * u, False) ** 2) ** 8 < 9
    outer = F(
        product(
            [40 * Q, powup(up(density), (300 + 96) * 128 + 768), powup(full(s), 96)]
        ),
        Q,
    )
    face = F(4, 3) * step
    fees = F(7, 8) * price(step, 2, grade) + F(3, 32) * price(face, 2, grade)
    fixed = (
        phi * 114688 * 135 / 2
        + 2 * phi
        + td * 1024 * 12152 * F(85, 4)
        + t * 958000000
        + t * L / shift
        + s * (1166000 + 41664 - 25033103)
        + tilt * fees
    )
    inner = F(
        product(
            [
                up(F(1000, 999)),
                bigexp(F(".1")),
                powup(up(density), 256),
                powup(low(step), 448),
                powup(low(face), 48),
            ]
        ),
        Q,
    )
    r = F(full(4 * u), Q)
    main = (F(Q, explow(-fixed)) * outer) ** 20 * inner**18 * r**9
    print(
        "two",
        step,
        T,
        L,
        float(t * 10**9),
        float(fees),
        (log(main.denominator) - log(main.numerator)) / 20,
        flush=True,
    )
    assert main < (F(Q, bigexp(92)) - error()) ** 20


if __name__ == "__main__":
    signs()
    clip()
    ranks()
    rounding()
    for case in [(94, 86, 17), (100, 92, 23), (106, 98, 29), (110, 102, 33)]:
        check(*case)
