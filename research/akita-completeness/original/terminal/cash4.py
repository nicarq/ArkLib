from collections import Counter
from math import isqrt

from dualcert import adj, rate, rise
from tilted4 import F, Q, bigexp, ceil, explow, log

assert __debug__

tiers = [
    (8, 0),
    (10, F(".2")),
    (11, 4),
    (12, 14),
    (14, 24),
    (17, 35),
    (21, 46),
    (26, 58),
]


def main(whole):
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
    for f, charge in tiers:
        opt = []
        for j in range(40, 121, 10):
            t, L = rate(j, whole)
            t = F(ceil(t * 10**6), 10**6)
            L -= F(603, 10**6)
            w = 2 * t * F(".283") * f
            if w + 2 * beta * t * f >= 1:
                continue
            assert 2 * t * f <= 2
            q = (p + F(2, 1230)) * t
            b = (p * (1 - 3 * p) / 2 + (m - p) ** 2) * t**2 + rise(w) / (2 * f * f)
            assert q <= F(".025") and b <= F(".0022")
            cost = now + q * 1350 - L - 324 * t + b * 2200
            opt.append((t, cost))
        total = 0
        for r, count in radii.items():
            best = 100
            for t, cost in opt:
                root = F(1 + isqrt(int(2 * beta * T * r * 10**12 / theta)), 10**6)
                lam = max(K, (root - 1) / (2 * beta * (T - t)))
                fac = 1 / (1 + 2 * beta * lam * (T - t))
                z = 2 * beta * T * r * fac**2
                assert 0 <= z <= theta
                best = min(
                    best, cost - r * (1 - 2 * beta * T * lam * fac) + z * (K - lam)
                )
            c = F(ceil(10000 * best), 10000)
            assert c < 0
            total += F(count * Q, explow(-c))
        total = (
            (total + 41 * 64 * F(Q, explow(130)))
            * F(200, 314)
            * F(bigexp(F(".031")), Q)
        )
        print("log", whole, f, log(float(total)), flush=True)
        assert total * bigexp(99 - charge) < Q


if __name__ == "__main__":
    c = F(3, 1) / (2 * F(".2625") * F(".13"))
    assert 420 > (1 + F(".2625") * 2 * F(".13") * F("23.2")) ** 2 * c
    assert (2 * F(662, 100) - 1) * F("20.49") >= 130 + 3 * F("23.2") + c
    assert F("6.62") ** 2 < c and F("20.49") ** 2 < 420
    assert 41 * Q < explow(5)
    for whole in [1, 2]:
        main(whole)
    for e, d, slack in [(4, 25, F("2.7")), (5, 80, F("1.62")), (6, 640, 0)]:
        cost = F(2, 3) * F("1.01") * F(bigexp(e), Q) + d
        assert cost * bigexp(slack) + bigexp(5) < explow(7)
