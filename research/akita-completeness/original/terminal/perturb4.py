from collections import Counter

from rayproof import u
from shape4 import F, Q, adj, bigexp, ceil, explow, log, price, rate, rise, up

assert __debug__


def checks():
    for radius, t, proxy in [(F("2.5"), 134, 22), (F(".12"), 3000, 1)]:
        d = 1 - F(224 * t * proxy, 10**6)
        assert 0 < d < 1
        assert explow(t * radius - 1 - 130) * d**170 > 192 * t * radius * Q
    assert 96 * 17**16 * 10**6 * Q < explow(F(33, 4) ** 2)
    assert 170 * 6 * 224 * 56 < 12800000
    assert 5070000 * 224 <= 1145 * 10**6
    assert 3 * 16 * 8**2 == 3072
    assert 3 * 16 * 4 * 2**2 == 768


def quad(t):
    root = F(1)
    for _ in range(8):
        root = up((root + 2 * t / root) / 2)
    assert root**2 >= 2 * t
    k = 11 + 5 * root
    w = 2 * root * 37 * F(".000448") * k
    assert w < 1
    l = 1 + 2 * w / (3 * (1 - w))
    h = 170 * 21**2 * F(".000256") ** 2
    tr = (
        2
        * t
        * (
            l * h * (F(49, 16) * 768 + F(1, 16) * 2304)
            + 42 * F(".000448") * 4 * F("12.8") / (1 - w)
        )
    )
    n = 2 * t * (l * h * F(49, 16) + 42 * F(".000448") * F(".24") / (1 - w))
    assert 2 * n < 1
    return up(tr * (1 + n / (1 - 2 * n)) + F(".00001"))


def linear(t):
    n = t * 3 * 22 * F(".000448") * 105
    tr = t * F(".018304") * (36 * 13 + F("6.5") * 1145 + F("3.25") * 300)
    assert 2 * n < 1
    return up(tr * (1 + n / (1 - 2 * n)))


def run(whole):
    f = 5
    norm = 47
    lam = 24
    a, m = F(".27"), F(".2391")
    p = a / (1 + a)
    beta, T = m + F(2, 1230), F(".13")
    opt = []
    now = adj(a)
    he, hq, hn = F(".07"), F(".09"), F(".18")
    h = 1 - he - hq - hn
    for j in range(40, 121, 10):
        t, L = rate(j, whole)
        t = F(ceil(t * 10**6), 10**6)
        L -= F(603, 10**6)
        w = 2 * t * F(".283") * f
        assert w + 2 * beta * t * f < 1 and 2 * t * f <= 2
        q = (p + F(2, 1230)) * t
        b = up(
            (p * (1 - 3 * p) / 2 + (m - p) ** 2) * t**2
            + rise(w) / (2 * f * f)
            + q * F("29.934") / (2 * norm)
        )
        cost = (
            now
            + q * (F("29.934") * norm / 2 + 47 + 2 * f)
            - L
            - 324 * t
            + b * (712 - F("2.8") * 1152 - 768 * F("1.4") ** 2 - 4 * F("1.4") * 23 * u)
        )
        s = b * F("2.8") * 224 / 10**6
        cost += s * (5070000 + 1024 * 224 * F(43, 2)) + 1024 * 416 * s * s * 514 / he
        v = 1 / (1 - F(5, 11) - F(1, 9))
        cost += hq * quad(b * v * F("1.35") / hq) + b * v * (1 + F(20, 7)) * F(
            ".24"
        ) * F("12.8")
        cost += hn * linear(b / hn)
        fac = 1 / (1 + 2 * beta * lam * (T - t))
        opt.append((cost, 1 - 2 * beta * T * lam * fac, 2 * beta * T * fac**2, b))
    total = 0
    radii = Counter(
        2 * (i * i + j * j)
        for i in range(-15, 16)
        for j in range(-15, 16)
        if 2 * (i * i + j * j) <= 420
    )
    for r, count in radii.items():
        best = 100
        for cost, slope, z, b in opt:
            theta = r * z
            v = cost - r * slope
            hx = v - 2 * theta
            mx = v + h * price(theta / h)
            candidates = [F(ceil(10000 * x), 10000) for x in (hx, mx)]
            if max(candidates) >= 0:
                continue
            best = min(best, sum(F(Q, explow(-x)) for x in candidates))
        assert best < 1
        total += count * best
    total *= F(200, 314) * F(bigexp(F(".031")), Q)
    print("main", whole, log(float(total)), flush=True)
    law = F("1.01") ** 2
    total = (
        law * (total + 41 * F(Q, explow(120)) + 82 * F(Q, explow(130)))
        + 41 * 64 * F(Q, explow(F(".26") * 420))
        + F(Q, explow(94))
    )
    print("total", whole, log(float(total)), flush=True)
    assert total * bigexp(F(92)) < Q


if __name__ == "__main__":
    checks()
    for whole in [1, 2]:
        run(whole)
