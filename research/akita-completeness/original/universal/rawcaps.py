import sys
from pathlib import Path

sys.path.extend(
    str(Path(__file__).resolve().parents[1] / folder) for folder in ("l3", "terminal")
)
from functools import cache
from math import comb, factorial

from center import charge, grid
from damping import GRADES, alpha, upper
from earlier import abs_hat
from earlytrace import hconst
from projection import middle
from rawlinear import B, F, P, ceil, ex, logup, m2, root, sin_range

assert __debug__
n = 244 * 16


def exp(x):
    return ex(F(x) / 32) ** 32


def operator():
    assert F(16 * P**2, sin_range(4)[0] ** 2) < 106260
    assert (root(128 * F(21, 4)) + 8) ** 2 + F(106260, 64) < 3300
    value = F(1, 10**6)
    assert 23 // 11 == 32 // 11
    assert all((8 * i + 7) // 11 < (8 * (i + 3)) // 11 for i in range(11))
    lanes = [1 if i % 4 == 0 else 2 for i in range(16)]
    x = (
        F(11264, 3)
        * F(3300, 106260)
        * sum(ex(value * 3 * w * 106260) - 1 for w in lanes)
        - value * 1750 * 10**6
    )
    assert x < -220
    assert 66 * 256 * 28 * 106260 + 1750 * 10**6 < 52100 * 10**6
    assert F(128 * 1250, 2 * 52100) < F("1.54")
    assert 112 * 128 == 14336
    assert charge(1, 0, 0) + charge(0, 1, 0) < 58

    def dig(h):
        return (h + 8) % 16 - 8

    low = [dig(i) for i in range(256)]
    mid = [dig((i + 8) // 16) for i in range(256)]

    def average(t):
        return F(sum(t), 256) + 2 * sum(
            p * abs_hat(t, h) for h, p in enumerate(grid(), 1)
        )

    assert average([2 * i + 1 for i in low]) <= F(".002")
    assert average([2 * i + 1 for i in mid]) <= F("2.86")
    f = average([x * x + y * y for x, y in zip(low, mid)])
    ee = n * 224 * f + (4096 - n) * 2 * 14336 + root(F(110 * 31 * n * 416 * 128**2, 2))
    print("low energy", float(f), float(ee))
    assert ee < 58000000


def late():
    t = F(1, 2500)
    cells = 43 * 32
    y = sum(
        num * cells * logup(sum(ex(t * w * i * i) for i in range(-8, 8)) / 16)
        for w, num in [(1, 32), (2, 96)]
    )
    assert y - t * 7600000 < -110
    t = F(1, 10000)
    d = 1 - 4760 * t
    assert cells * (logup(1 / d) + t * 3584 / d - t * 22500) < -110
    assert (
        F(7, 4) * (67 * 32) * 818745 + 2 * (cells * 22500 + 5 * 128 * 22500)
        < 3170 * 10**6
    )
    assert 67 * 32 * 14336 + 7600000 + 5 * 687165 < 41800000
    t = F(60)
    v = F(85, 4) * 16 * 128 * B / 32
    assert 43 * t * (m2 + 2 * v) / (1 - 2 * t * v) - t * 32 * F(".25") < -110


def hbound(k):
    u = F(max(76, min(99, 100 - round(146 / (k + 1)))), 100)
    y = F(21, 40) * 52100 * (k + F("1.54") * logup(1 / (1 - u))) / u
    return min(
        58730000,
        min(
            ceil((917504 * hconst(b) + y * 10**6) / b) for b in range(42000, 65001, 500)
        ),
    )


@cache
def group(g, d, b):
    r = 4 if g <= 45 else 2
    assert (
        43**r * upper((F("25.8") - alpha(d, b, r) * 196 / r) / 256) ** 256
        + 256**r * upper((F("25.8") - 76) / 256) ** 256
        < 1
    )
    value = 0
    for i in range(1, r + 1):
        a = alpha(d, b, i)
        h = sum(
            upper(-a * j * j) * P / (16 * sin_range(2 * j)[0]) for j in range(1, 15)
        )
        v = h**i * F(comb(r, i) * factorial(i), r**i)
        while F(value, 1000) ** i < v:
            value += 1
    return 8 // r, F(value, 1000)


@cache
def lowprice(c, m):
    return logup(F(c, c - 4760)) + F(m * m, c - 4760)


def spectral(k):
    g, d, b, *_ = next(z for z in GRADES if (z[0] - 9) * F(".693") > k + F("1.10"))
    assert ex(-F("1.10")) + ex(-F("1.10")) + 63 * ex(-F("5.25") / 4) ** 4 < 1
    a, beta = group(g, d, b)

    def pair(m, rate):
        p = k + F(rate)
        l = min(
            c * (n * lowprice(c, m) + 48 * p)
            for c in (8000, 10000, 13000, 16000, 22000, 30000, 38000)
        )
        u = min(
            c * (n * middle(c, 1, m, a, beta) / 8 + 48 * p)
            for c in (
                25000,
                28000,
                32000,
                35000,
                38000,
                42000,
                47000,
                50000,
                54000,
                58000,
                64000,
                72000,
            )
        )
        return l + u

    assert (1 + F(1, 2**200)) ** 128 <= 1 + F(1, 10**7)
    return ceil(2 * max(pair(57, "1.10"), pair(17, "5.25")) + F(7, 4) * 384 * 818745)


@cache
def bins():
    return tuple((hbound(k), spectral(k)) for k in range(1, 111))


if __name__ == "__main__":
    operator()
    late()
    for i, b in enumerate(bins(), 1):
        if i in (1, 10, 20, 40, 60, 80, 100, 110):
            print(i, *b)
