from collections import Counter
from math import factorial

from dualcert import adj, rate, rise
from tilted4 import F, Q, bigexp, ceil, explow, log

assert __debug__


def proof(whole):
    lam, f, D, norm = 24, F("4.5"), 1463, 47
    a, m = F(".27"), F(".2461")
    x = F("6.18")
    poly = [m * (1 + a) - a] + [
        a * (m * (2 * i + 1) - 1) / factorial(2 * i + 1) for i in range(1, 10)
    ]
    assert 5 * m >= 1
    assert sum(i * v * x**i for i, v in enumerate(poly)) >= 0
    assert sum((1 - i) * v * x**i for i, v in enumerate(poly)) >= 0
    p = a / (1 + a)
    beta, T = m + F(2, 1230), F(".13")
    opt = []
    now = adj(a)
    for step in range(40, 121, 10):
        t, L = rate(step, whole)
        t = F(ceil(t * 10**6), 10**6)
        L -= F(603, 10**6)
        w = 2 * t * F(".283") * f
        assert w + 2 * beta * t * f < 1
        heat = F(ceil(10**6 * rise(w) / 2 * (norm / f) ** 2), 10**6)
        base = (
            now
            + (p + F(2, 1230)) * t * D
            + p * (1 - 3 * p) * t**2 * norm**2 / 2
            - L
            - 324 * t
            + heat
        )
        slope = 1 - 2 * beta * T * lam / (1 + 2 * beta * lam * (T - t))
        opt.append((base, slope))
    total = 0
    radii = Counter(
        2 * (i * i + j * j)
        for i in range(-14, 15)
        for j in range(-14, 15)
        if 2 * (i * i + j * j) <= 370
    )
    for r, count in radii.items():
        q = F(ceil(1000 * min(base - r * slope for base, slope in opt)), 1000)
        assert q < 0
        total += F(count * Q, explow(-q))
    tail = 41 * F(Q, explow(F(".30") * 370)) * 64
    total = (total + tail) * F(200, 314) * F(bigexp(F(".031")), Q)
    print("log", log(float(total)), flush=True)
    assert total * bigexp(F("93.33")) < Q
    assert total * F(bigexp(F(1)), Q) + F(Q, explow(94)) < F(Q, bigexp(92))


if __name__ == "__main__":
    proof(1)
    proof(2)
