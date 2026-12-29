from fractions import Fraction as F
from math import ceil, comb, factorial

from law import exp
from projection import lg
from signtier import root, upper

assert __debug__
scale = 10**40
n = 128
t = F(".043")


def up(x):
    return ceil(scale * x)


def combine(a, b, size, total):
    k = total - size
    out = []
    for j, row in enumerate(binom):
        v = sum(c * a[i] * b[j - i] * size**i * k ** (j - i) for i, c in enumerate(row))
        d = total**j * scale
        out.append((v + d - 1) // d)
    return out


binom = [[comb(j, i) for i in range(j + 1)] for j in range(n + 1)]


def phase():
    masses = [F(1)]
    for _ in range(124):
        acc = [F(0)] * (len(masses) + 2)
        for i, x in enumerate(masses):
            for h, p in enumerate([F(".75"), F(".06425"), F(".18575")]):
                acc[i + h] += x * p
        masses = acc
    assert sum(masses) == 1
    total = 0
    for j, m in enumerate(masses):
        v = F(".9747") ** j
        a = [scale, up(v), up((1 + v**4) / 2), up(v)] + [scale] * (n - 3)
        for h in [1, 2, 4, 8]:
            a = combine(a, a, h, 2 * h)
        a = combine(combine(a, a, 16, 32), a, 32, 48)
        total += m * sum(F(20**i * a[2 * i], factorial(i) * scale) for i in range(65))
    total += F(20**65, factorial(65)) / (1 - F(20, 66))
    total *= F("1.01") * F("1.05") * F("1.000000005")
    assert total < exp(F("2.94"), False)
    print("phase", float(total))


def sign():
    acc = 0
    endpoints = [0, 20, 48, 96, 150, 180, 212]
    for lo, hi, z, p in zip(
        endpoints[:-1],
        endpoints[1:],
        [0, 300, 388, 457, 502, 520],
        map(F, ["1", "1.85", "1.63", "1.39", "1.28", "1.17"]),
        strict=True,
    ):
        y = (1 + F(".525") * hi) * F(".16") / 3
        b = F("2.6") + y + 2 * root(F(".004") * y)
        assert 2 * p * t * b < 1 and exp(F(z, 100), False) >= lo
        rate = (
            t * (F("13.5") + b) / (1 - 2 * p * t * b)
            - (1 - 1 / p) * max(0, lo - 1 - F(z, 100)) / 2
        )
        acc += upper(rate)
    assert acc < exp(26 * t, False)
    print("sign", float(acc))


def high():
    def cost(x, y, a):
        p = F(".525") * a
        assert 0 < p * y < 1
        return (p * x + lg(1 / (1 - p * y)) - p * y) / 2

    r = F(38, 10**6)
    s = F(140, 10**6)
    cap = 57000
    u = (
        upper(cap * r)
        + upper(cost(87000, 43000, r))
        + 63 * upper(cost(50000, 11500, s) - (s - r) * cap)
    )
    assert u < exp(F("2.70"), False)
    print("high", float(u))


def constants():
    G = F(".993612")
    eta = F(341, 872)
    h = F("5.224")
    a = 28 * G**1364
    b = 224 * h**2 * ((1 - eta) * G**1364 + eta * G**928)
    e = F("7.14")
    assert 224 * ((1 - eta) * (h * G**682 + a) ** 2 + eta * (h * G**464 + a) ** 2) < e
    c = F(17, 256)
    x = (
        4
        * 171**2
        * 64
        * F("3.25")
        * 57**2
        * 6
        * (root(2 + 2 * (1 + c) ** 2) + root(2 * (4 + c * c)) / 16) ** 2
        / 10**12
    )
    assert x * b < F("16.6")
    alpha = 8 * 171 * 64 * e * F("3.25") * (1 + F(1, 256)) / 10**12
    beta = (
        2
        * 6
        * (171 * 64 * e) ** 2
        * F("3.25")
        * ((1 + F(1, 256)) ** 2 + F(4, 256))
        / 10**12
    )
    assert alpha < F("2.04e-6")
    assert beta < F(".244")
    assert root(beta) + root(x * 224) * a < F(".60")
    v = F(".0058")
    s, p, y = map(F, [".189", ".0316", ".0194"])
    assert s + p + y == F(".24")
    l, m, r, d = map(F, ["1.4", "6.55", "10.3", "28"])
    assert sum(1 / i for i in [l, m, r, d]) <= 1
    assert v * l <= s * t
    assert v * m * F("16.6") <= p * 20
    assert v * r * 6 * F("2.04e-6") <= y * F("38e-6")
    total = v * (26 * l + F(".60") ** 2 * d) + p * F("2.94") + y * F("2.70")
    assert total < 72 * v
    print("fee", float(total / v))


if __name__ == "__main__":
    constants()
    sign()
    high()
    phase()
