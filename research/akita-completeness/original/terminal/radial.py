from fractions import Fraction as F
from functools import cache
from math import ceil, factorial, isqrt, log, sqrt

from dualcert import adj, rate, rise
from gramprice import refs
from projection import lg
from tilted4 import Q, bigexp, explow

assert __debug__

A = F("1.4")
G = 20
T = F(".097")
K = F("23.2")
V = F(".0058")
C = 2 * (G - A) ** 2
U = F(".27")
P = U / (1 + U)
M = F(".2391")
B = M + F(2, 1230)
N = 26
D, H = refs(192)


def upwards(x, scale=10**12):
    return F(ceil(x * scale), scale)


def floor_sqrt(x):
    return F(isqrt(int(x * 10**24)), 10**12)


def exp_upper(x):
    z = upwards(x, 10**7)
    assert z < 0
    return F(ceil(F(10**110 * Q, explow(-z))), 10**110)


@cache
def option(j):
    t0, price = rate(j, 2)
    t1, price1 = rate(j, 1)
    assert t0 == t1 and price <= price1
    t = upwards(t0, 10**6)
    q = (P + F(2, 1230)) * t
    w = 12 * F(".283") * t
    assert t < T and w + 12 * B * t < 1 and 2 * B * t * G < 1

    def h(x):
        return (lg(1 / (1 - 2 * B * t * x)) / 2 - q * x) / x**2

    b = upwards(
        max(h(6), h(G), (P * (1 - 3 * P) / 2 + (M - P) ** 2) * t**2 + rise(w) / 72)
    )
    v = q / (4 * A) + b
    assert 0 <= v <= V and (q + 2 * A * b) * 224 < F("5.91") and 224 * q < F("4.58")
    cost = adj(U) + q * D + b * H - price + F(603, 10**6) - 324 * t + (V - v) * 192
    saving = V * C + 2 * q * G + 2 * b * (G**2 - (G - A) ** 2)
    return (t, q, cost, saving)


def propose(r, j):
    t, q, cost, saving = map(float, option(j))
    a = min(
        1 / (1 + 2 * float(B * K) * (float(T) - t)), sqrt(3 / (2 * float(B * T) * r))
    )
    z = 2 * float(B * T) * a * a * r
    b = r * (-1 + float(T) * (1 - a) ** 2 / (float(T) - t))
    l = log(r) - saving
    return (
        cost + float(K) * max(2 * q, z) + b + max(0, l, 2 * l - log(2), 3 * l - log(6))
    )


def check_bin(lo, hi, j):
    t, q, cost, saving = option(j)
    factor = 1 / (1 + 2 * B * K * (T - t))
    capped = 2 * B * T * hi * factor**2 > 3

    def exponent(r):
        if capped:
            z = F(3)
            x = z / (2 * B * T)
            tangent = T * (r + x - 2 * floor_sqrt(r * x)) / (T - t)
        else:
            z = 2 * B * T * r * factor**2
            tangent = r * T * (1 - factor) ** 2 / (T - t)
        assert 0 <= z <= 3
        return cost - r + tangent + K * max(z, 2 * q)

    ratio = hi * exp_upper(-saving)
    envelope = max(ratio**m / factorial(m) for m in range(N + 1))
    return upwards(
        (hi - lo) * envelope * (exp_upper(exponent(lo)) + exp_upper(exponent(hi))) / 2,
        10**100,
    )


def tail():
    c = 3 / (2 * F(".2625") * T)
    b = 2 * floor_sqrt(420 * c)
    assert c <= 420 and b > 2 * N + 1
    mass = 420 * exp_upper(-V * C)
    upper = 41 * 840 * exp_upper(192 * V + mass + 3 * K + c - b) / (b - 2 * N - 1)
    assert upper * bigexp(130) < Q
    return upper


def verify():
    start = 41 * exp_upper(V * (192 - (N + 1) * C))
    assert start * bigexp(102) < Q
    options = tuple(range(40, 103, 2))
    for j in options:
        option(j)
    value = tail()
    width = F(1, 2)
    for i in range(int(420 / width)):
        lo, hi = width * i, width * (i + 1)
        j = min(options, key=lambda h: propose(float(lo + hi) / 2, h))
        value += check_bin(lo, hi, j)
    print("radial cost", log(float(value)), "discard", log(float(start)))
    bound = F("98.44")
    assert (value + start) * bigexp(bound) < Q
    assert F(bigexp(F("6.25")), explow(bound)) + F(Q, explow(94)) < F(Q, bigexp(92))


if __name__ == "__main__":
    verify()
