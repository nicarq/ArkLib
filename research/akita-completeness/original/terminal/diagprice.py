from fractions import Fraction as F
from math import ceil

from jointquad import P, cos_range, power, root, sin_range, spectrum
from law import exp
from projection import lg
from signtier import upper

assert __debug__
u = F(38, 10**6)
w = F(140, 10**6)
v = F(".0058")
r = F(".00050")
charge = F(".08")


def low():
    a = [1] + [0] * 31
    for x, n in [([1, 0, 1], 16), ([1, 0, 6, 0, 1], 16), ([1, 1], 32)]:
        for _ in range(n):
            a = [
                sum(a[i - j] * b for j, b in enumerate(x) if j <= i) for i in range(32)
            ]
    assert a[31] < 2**72
    assert 384 * 2**189 <= 2 ** (11 * 18)


def base():
    def square(g):
        lo = hi = 0
        for h in [sin_range, cos_range]:
            a = b = 0
            for j in range(80):
                m = 1 if j < 16 or j >= 64 else 2
                c, d = h(4 * g * j)
                a += m * c
                b += m * d
            lo += max(0, a, -b) ** 2
            hi += max(-a, b) ** 2
        return F(lo, 4 * P**2), F(hi, 4 * P**2)

    total = off = 0
    for f in range(1, 32, 2):
        s = [square(f + 64 * j) for j in range(4)]
        for j, (a, b) in enumerate(s):
            for row in range(6):
                m = sum((row * 512 + k) % 3 < 2 for k in range(512))
                assert 341 <= m <= 342
                z = F("2.9") + (
                    23 * F(".625") ** 2 / F("7.72715") if f == 1 and j == 0 else 0
                )
                x, y = [m * F("1.75e-6") * (h + 4760) - z for h in (a, b)]
                total += 2 * max(x * x, y * y)
                off += (
                    2
                    * b
                    * sum(t for i, (_, t) in enumerate(s) if i != j)
                    * (m * F(".25e-6")) ** 2
                )
                assert y <= ({1: F(".70"), 3: F(".11")}.get(f + 64 * j, 0))
    print("baseline", float(total + off), float(2 * root(off)))
    assert total + off <= F("8.3") and 2 * root(off) <= F(".09")


def middle():
    a = F(341, 872)
    m = (1 - a) * power(1364) + a * power(928)
    c = 6 * F("1.75e-6") ** 2 * 171**2 * 128**2
    x = sum(spectrum(1)[h] * power(120 * (h * h - 1)) for h in range(1, 10))
    tail = sum(
        b * d * power(70 * (min(i * i, 54) + min(j * j, 54)))
        for i, b in enumerate(spectrum(1))
        if b
        for j, d in enumerate(spectrum(1))
        if d and i + j >= 10
    )
    pair = (224 * m) ** 2 + F(2, 9) * power(928) * 4 * 20
    cross = c * (root(pair) * x * x + 224 * tail) ** 2
    y = spectrum(2)[1]
    diag = c * 416 * y**2 * m
    rem = root(c * 416) * 79 * power(1856)
    e = 2 * 6 * 171**2 * 4 * 64 * F("3.25e-12") * 57**2 * 224
    mean = root(e * F("5.224") ** 2 * m)
    rem += root(e) * 28 * power(1364)
    print("middle", *[float(z) for z in [cross, diag, mean, rem]])
    assert cross <= F(".88") and diag <= F("2.78")
    assert mean <= F("2.55") and rem <= F(".08")


def raw():
    def ab2(L):
        n = 0
        for h in (sin_range, cos_range):
            s = [h(4 * j) for j in L]
            n += max(0, sum(x for x, _ in s), -sum(y for _, y in s)) ** 2
        return n

    acc = 0
    for g in range(1, 128, 2):
        bound = []
        for f in range(1, 256, 2):
            a = ab2([(k + 48 * (k >= 16)) * f - 4 * k * g for k in range(32)])
            b = ab2([0] + [j * (i * 16 * f - g) for i in (-1, 1) for j in (1, 2, 3)])
            if a * b:
                y = 43000 if f in [1, 255] else 11500
                bound.append(ceil(F(6 * y * 128**2 * P**4, 64 * a * b)))
        h = min(bound)
        assert h <= 2900
        acc += 2 * h * h
    assert acc <= 250000000
    assert 6 * (87000 + 63 * 50000) <= 304000 * 64


def cost():
    def det(a, x, y, z):
        p = F(".525") * a
        assert 0 < p * y < 1
        return (p * x + z * (lg(1 / (1 - p * y)) - p * y) / y**2) / 2

    assert det(u, 87000, 43000, 43000**2) < F("1.415")
    assert det(w, 50000, 11500, 11500**2) < F("2.348")
    assert det(r, 304000, 2900, 250000000) < F("51")
    assert lg(64 / (1 - F("33.6") * F(".012")) ** 11) < F("9.85")
    assert exp(F("1.6"), False) * F(".4") < 2
    assert 128 * F("7.14") / 2 < 22**2
    assert 171 * (F(17, 256) * 57 + F(22, 16)) ** 2 < 68**2
    assert 171 * (F(17, 256) * 17 + F(22, 16)) ** 2 < 33**2
    assert 6 * F("6.5e-12") * 171**2 * (F(17, 256) ** 4 * 3584 * 57**2) < F(".017") ** 2
    assert 6 * F("6.5e-12") * (171 * 64 * F("7.14") / 256) ** 2 < F(".002") ** 2


def diag(a):
    h = min(1, (a + F("2.94")) / 20)
    mid = root(F(".88") + F("2.78") * h) + F("2.55") * root(h) + F(".08")
    k = min(10571, (a + F("9.85")) / F(".012"))
    q = (
        F("42.5") * k / 65536
        + F(".34") ** 2
        + 2 * (F(".30") * k + F("1.4") * root(2 * k)) / (256 * 16)
    )
    var = root(F("6.5e-12") * 6 * 171**2 * 224 * 64 * 77 * q)
    x = a + F("1.415")
    y = a + F("2.348")
    b = (y + 3) / w
    e = (a + F("51")) / r
    first = 6 * (max(F("1.6"), x) / u) ** 2
    rest = min(378 * (y / w) ** 2, 64 * b * e + 378 * F(".05") * (b / w + 2 / w**2))
    high = (
        root(root(F("6.5e-12") * (first + rest))) + root(F(".017")) + root(F(".002"))
    ) ** 2 + var
    c1 = F("1.75e-6") * ((root(x / u) + 68) ** 2 + 38304 * q)
    c3 = F("1.75e-6") * ((root(y / w) + 33) ** 2 + 38304 * q)
    cross = 24 * (F(".70") * c1 + F(".11") * c3) + F(".09") * high
    return (root(F("8.3") + high**2 + cross) + mid) ** 2


def price():
    assert exp(F(3), False) > 20
    assert F("1.01") ** 2 * 3 < exp(F(2), False)
    for start, stop, n in [(0, 3, 32), (3, 20, 8), (20, 104, 1)]:
        for i in range(start * n, stop * n):
            a = F(i, n)
            b = diag(a + F(1, n))
            assert b <= 41 + 8 * a + 2 * max(0, a - 29), (a, float(b))
    t = v / charge
    assert 10 * t < 1
    p = (
        F("1.01") ** 2
        * upper(33 * t)
        * (1 / (1 - 8 * t) + upper(-30 * (1 - 8 * t)) / (1 - 10 * t))
    )
    print(float(p), float(lg(p) * charge / v))
    assert p < exp(46 * t, False)


if __name__ == "__main__":
    raw()
    low()
    base()
    middle()
    cost()
    price()
