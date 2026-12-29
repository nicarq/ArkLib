from contextlib import redirect_stdout
from fractions import Fraction as F
from io import StringIO
from itertools import product
from math import ceil

from jointquad import G, power, root, spectrum
from law import exp
from lowerprofile import caps, levels, price, v
from relax import lower, proxy
from signtier import upper

assert __debug__


def strengthened():
    prices = {}
    p = F(".36")
    norm = (2**98 * p**31 * (1 - p) ** 97) ** 11
    for j, rate, t in [(1, ".73", 700), (2, ".51", 1000), (3, ".37", 1300)]:
        h = (1,) * (4 - j) + (2,) * j
        x = F(rate)
        y = 1
        for d in (1, 2, 2, 2):
            z = 0
            for ss in product((-1, 0, 1), repeat=4):
                n = sum(map(abs, ss))
                s = sum(k * i for k, i in zip(h, ss))
                z += (1 - p) ** (4 - n) * (p / 2) ** n / exp(d * x * s * s, False)
            y *= z
        assert y**88 * exp(129 + x * t / 4, True) < norm
        D = t - lower(h)
        assert 400 < D <= 1137
        prices[h] = max(F(".149"), power(D - 400) * F(1456, 1856 - D) ** 4)
    assert 3 * 8 * 128**4 < exp(F(23), False)
    q = 0
    for h in product(range(1, 7), repeat=4):
        if sum(h) > 9:
            continue
        v = power(lower(h)) * prices.get(tuple(sorted(h)), 1)
        for k in h:
            v *= spectrum(1)[k]
        q += v
    print("weighted constants", float(q))
    assert q < 1200


def bound(V, m):
    assert m <= 218
    n = 682 - m
    B = 128 * (F("3.25") * F("3.0625") * V + 4 * F(".1875") * (V + 341**2))
    a = F(341, 4 * m)
    t = (1 - a) / 582**2 + a / (n - 100) ** 2
    z = 2 * 224**3 * power(1637)
    q = (
        power(400)
        * F(16 * 168, 256)
        * (F(".42") * n / (n - 100)) ** 2
        * B
        * 416
        * t
        * F(3, 5)
    )
    return ceil(F(3, 8) * (z + q))


def cost(V, m):
    p, q, z = price(V, m)
    r = bound(V, m)
    L = 8 * (22 * 112) ** 2
    mixed = 4 * (9200000 + 185000 * (p - 12))
    far = 224 * F("22.65") + 2 * (353 + 30 * (p - 12))

    def u(r):
        return F(8, 3) * (26250000 + 441000 * (p - 12) + 11200 * q * root(q) + 2000 * r)

    T = L + 2 * mixed + u(r)
    S = F("24.4") * 224 + far
    d = 4 * (480 - 136) * root(T * S) / 64
    k = r + ceil(d * 3 / 16000)
    assert u(k) - u(r) >= d and u(k) <= 855**4
    assert 480**2 >= 64 * 3584
    assert u(k) >= far**2
    with redirect_stdout(StringIO()):
        W = proxy(p, q, k, z)
    return r, k, W


def check():
    strengthened()
    assert F(1856 - 1137, 1456) > F(".38")
    assert power(902) < F(".149") * F(".38") ** 4
    for i in range(150, 380):
        n = 400 + (1456 * (999 - i)) // 1000
        assert power(n - 400) < G**1237 + F(".149") * F(i, 1000) ** 4
    fees = []
    prev = 0
    for a in levels:
        r, k, w = cost(*caps(a))
        fees.append((prev, v * w))
        print(a, r, k, float(w), float(v * w))
        prev = a
    for b, charge in [
        (35, 1988),
        (40, 1522),
        (45, 1113),
        (50, 1096),
        (55, 1095),
        (65, 1094),
    ]:
        b = F(b, 1000)
        y = 0
        for prev, s in fees:
            y += (2 if prev else 1) * upper(s / b - prev)
        assert F("1.01") * y < exp(F(charge - 214, 1000) / b, False)
        print(float(b), charge)


if __name__ == "__main__":
    check()
