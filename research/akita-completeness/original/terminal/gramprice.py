from collections import Counter
from math import isqrt

from dualcert import adj, rate, rise
from projection import lg
from tilted4 import F, Q, bigexp, ceil, explow, log

assert __debug__

tiers = (17, 18, 19, 20, 22, 24, 26, 28, 30, 35, 40, 45, 50)


def refs(y):
    a = F("1.4")
    w = F(224, 10**6)
    z = 10**7
    e = 172 * 30 * 224
    i = 192 * 112
    d2 = F("7.72715")
    l = (6 * F(5, 8) ** 2 + F("1.05") ** 2) / d2
    D = w * (z + e + i + 2400 * 56) - 1152 - 2 * F("23.2") + 2 * a + y / (4 * a)
    H = 2 * a * (w * (z + e + 272 * 56) - 1152 - 46 * l) - 896 * a * a + y
    return D, H


def main(whole, y=0):
    D, H = refs(y)
    a, m = F(".27"), F(".2391")
    p = a / (1 + a)
    beta, T = m + F(2, 1230), F(".13")
    theta = 3
    K = F("23.2")
    now = adj(a)
    radii = Counter(
        2 * (i * i + j * j)
        for i in range(-15, 16)
        for j in range(-15, 16)
        if 2 * (i * i + j * j) <= 420
    )
    for g in tiers:
        f = 6
        opt = []
        for j in range(40, 121, 10):
            t, L = rate(j, whole)
            t = F(ceil(t * 10**6), 10**6)
            L -= F(603, 10**6)
            w = 2 * t * F(".283") * f
            if w + 2 * beta * t * f >= 1 or 2 * beta * t * g >= 1:
                continue
            assert 2 * t * f <= 2
            q = (p + F(2, 1230)) * t
            b = (p * (1 - 3 * p) / 2 + (m - p) ** 2) * t**2 + rise(w) / (2 * f * f)

            def h(x, t=t, q=q):
                return (lg(1 / (1 - 2 * beta * t * x)) / 2 - q * x) / x**2

            b = max(b, h(f), h(g))
            if b > F(".0022"):
                continue
            assert q <= F(".025")
            assert (q + F("2.8") * b) * 224 < 7
            assert q / F("5.6") + b < F(".006665")
            cost = now + q * D - L - 324 * t + b * H
            opt.append((t, cost, q))
        total = 0
        for r, count in radii.items():
            best = 100
            for t, cost, q in opt:
                root = F(1 + isqrt(int(2 * beta * T * r * 10**12 / theta)), 10**6)
                lam = max(K, (root - 1) / (2 * beta * (T - t)))
                fac = 1 / (1 + 2 * beta * lam * (T - t))
                z = 2 * beta * T * r * fac**2
                assert 0 <= z <= theta
                best = min(
                    best,
                    cost
                    + max(0, 2 * q - z) * K
                    - r * (1 - 2 * beta * T * lam * fac)
                    + z * (K - lam),
                )
            c = F(ceil(10000 * best), 10000)
            assert c < 0
            total += F(count * Q, explow(-c))
        total = (
            (total + 41 * 64 * F(Q, explow(130)))
            * F(200, 314)
            * F(bigexp(F(".031")), Q)
        )
        l = F(int(-100 * log(float(total))), 100)
        assert total * bigexp(l) < Q
        assert l >= F(radii_prices[y][tiers.index(g)], 100)
        print("tier", y, whole, g, float(l), flush=True)


radii_prices = {
    0: (9955, 9946, 9934, 9913, 9506, 9361, 8559, 7589, 7548, 6477, 5360, 5289, 4170),
    192: (9880, 9869, 9854, 9830, 9418, 9259, 8480, 7526, 7482, 6423, 5319, 5241, 4139),
}

if __name__ == "__main__":
    for y in [0, 192]:
        print(y, *map(float, refs(y)))
        for h in [1, 2]:
            main(h, y)


def surplus():
    for y, level, head in [(0, F("99.50"), F("7.35")), (192, F("98.75"), F("6.60"))]:
        value = 0
        for a, l in zip((0,) + tiers, radii_prices[y] + (-500,), strict=True):
            tax = F(".03") * max(0, 2 * (a - F("1.4")) ** 2 - 300)
            value += F(Q, explow(F(l, 100) + tax))
        assert value * bigexp(level) < Q
        assert F(bigexp(head), explow(level)) + F(Q, explow(94)) < F(Q, bigexp(92))


if __name__ == "__main__":
    surplus()
