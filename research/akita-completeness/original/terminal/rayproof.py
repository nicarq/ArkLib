from collections import Counter

from dualcert import adj, rate, rise
from tilted4 import F, Q, bigexp, ceil, explow, log

assert __debug__

u = 6 * F(5, 8) ** 2 / (6 * F(5, 8) ** 2 + F("1.05") ** 2 + 4 + F(".53") ** 2)
bias = F(3, 2) * u
scale = F(2 * 22 * 112, 10**6) * F(7, 4) * u
base = F("23.55")


def layout():
    for row in range(30):
        for c in range(3):
            vary = {
                (r, j) for r in [c, c + 3] for j in range(c, 510, 3) if j // 8 != row
            }
            free = {(512 * r + j) // 3 for r, j in vary}
            fixed = {
                (512 * r + j) // 3
                for r in range(6)
                for j in range(c, 512, 3)
                if (r, j) not in vary
            }
            assert len(free) == len(vary) <= 340 and free.isdisjoint(fixed)


def moment(f, t, charge):
    b = F(2 * f + 3, 4)
    u = 5 / (t * b)
    d = 1 - F(4928 * t, 10**6)
    assert 0 < u < 1 and 0 < d < 1
    assert d * (1 - u) * 2 * b <= F(".88") * f
    gap = t * ((1 - u) * b - 3 / d)
    assert gap > charge
    assert explow(gap - charge) * u**5 * d**170 >= Q


def price(z):
    y = scale * z
    assert 0 <= y < 1
    return z * ((base + bias) / (1 - y) - bias - 24) + 170 * (y + y * y / (2 * (1 - y)))


def tier(f, step, whole, h, mass, norm):
    lam = 24
    D = (1439 if norm == F("46.5") else 1454) + 2 * f
    assert (D - 2 * f - 47) ** 2 >= 7 * 128 * norm**2
    a, m = F(".27"), F(".2461")
    p = a / (1 + a)
    beta, T = m + F(2, 1230), F(".13")
    opt = []
    now = adj(a)
    for j in range(40, step + 1, 10):
        t, L = rate(j, whole)
        t = F(ceil(t * 10**6), 10**6)
        L -= F(603, 10**6)
        w = 2 * t * F(".283") * f
        assert w + 2 * beta * t * f < 1
        heat = F(ceil(10**6 * rise(w) / 2 * (norm / f) ** 2), 10**6)
        cost = (
            now
            + (p + F(2, 1230)) * t * D
            + p * (1 - 3 * p) * t**2 * norm**2 / 2
            - L
            - 324 * t
            + heat
        )
        fac = 1 / (1 + 2 * beta * lam * (T - t))
        opt.append((cost, 1 - 2 * beta * T * lam * fac, 2 * beta * T * fac**2))
    total = 0
    radii = Counter(
        2 * (i * i + j * j)
        for i in range(-15, 16)
        for j in range(-15, 16)
        if 2 * (i * i + j * j) <= 420
    )
    for r, count in radii.items():
        best = 100
        for cost, slope, z in opt:
            theta = r * z
            v = cost - r * slope
            prices = (v - 2 * theta, v + price(h * theta) / h)
            c = [F(ceil(1000 * x), 1000) for x in prices]
            if max(c) >= 0:
                continue
            best = min(best, sum(F(Q, explow(-x)) for x in c))
        assert best < 1
        total += count * best
    total *= F(200, 314) * F(bigexp(F(".031")), Q)
    print("log", f, log(float(total)), flush=True)
    if h == 1:
        return total
    return total * F(Q, explow((mass - F("4.1")) * (h - 1) / h))


def run(whole, norm):
    if norm == 47:
        main = tier(7, 120, whole, 1, 0, norm)
        rare = 0
    else:
        main = tier(10, 100, whole, 1, 0, norm)
        main += tier(11, 90, whole, 2, 17, norm)
        main += tier(14, 70, whole, 4, 39, norm)
        rare = 60 * 41 * F(Q, explow(122))
    assert price(24) - 9 * 24 < -120
    assert 1 / (1 + 2 * F(".2625") * F(".13") * 33) >= F(".30")
    tail = 41 * 64 * F(Q, explow(F(".26") * 420))
    law = F("1.01") ** 2
    total = law * (main + rare + 41 * F(Q, explow(120))) + tail + F(Q, explow(94))
    print("total", whole, float(norm), log(float(total)), flush=True)
    assert total * bigexp(F(92)) < Q


if __name__ == "__main__":
    layout()
    moment(10, 45, 17)
    moment(11, 43, 39)
    moment(14, 61, 122)
    assert explow(F("4.1")) > 60 * Q
    for whole in [1, 2]:
        run(whole, 47)
        run(whole, F("46.5"))
