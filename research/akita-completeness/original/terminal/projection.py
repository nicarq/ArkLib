"""Price each original paired column, summed over the original selection path."""

import sys
from fractions import Fraction as F
from functools import cache
from itertools import pairwise
from math import ceil, comb, factorial, isqrt
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "l3"))
from certificate import P, cos_range, sin_range
from damping import GRADES, alpha, upper
from weighted import RATE, V, bins, logup, lower_exp, u

assert __debug__
DEN = 10**6
TRACE = 62000000
LO = F(693147, 10**6)
INTERVALS = [8, 20, 45, 100, 180]


def maxabs(z):
    return max(abs(x) for x in z)


def geometry():
    for n in range(1, 128, 2):
        weights = P + sum(2 * maxabs(cos_range(64 * n * a)) for a in range(1, 4))
        assert 2 * (16 * weights) ** 2 <= (114 * P) ** 2
        if n >= 3:
            w = P + sum(sum(cos_range(64 * n * a)) for a in range(1, 4))
            a = abs(w) + 3
            assert (a * maxabs(sin_range(32 * n))) ** 2 <= 2 * (
                P * 17 * sin_range(2 * n)[0]
            ) ** 2
    for j in range(512):
        cells = [j + 512 * b for b in range(24)]
        cols = [p // 48 for p in cells]
        assert all(10 <= b - a <= 11 for a, b in pairwise(cols))
        assert cols[0] + 256 - cols[-1] >= 10
        assert all(sum(p // 16 % 3 == i for p in cells) == 8 for i in range(3))
        tap = ordinary = tail = 0
        for p in cells:
            c = p // 48
            assert len([b for b in range(110) if 16768 <= 256 * b + c < 28032]) == 44
            if p // 16 % 3 != 2:
                continue
            tap += 44
            tail += c >= 128
            for r in range(65):
                pos = 256 * r + c
                if pos % 6 == 0 and 1489 <= pos // 6 < 2560 and pos != 6 * 2220:
                    ordinary += 1
                if pos == 6 * 2220 + 1:
                    ordinary += 1
                if 4 <= r <= 34 and c == (226 if r == 26 else 2 * r + 24):
                    ordinary += 1
                if r == 20 and c == 11:
                    ordinary += 1
        assert tap == 352 and ordinary <= 70 and tail == 4
        t = [(1024 * r + k - 15808) // 128 for r in (22, 23) for k in (j, j + 512)]
        assert sum(not 60 <= i < 65 for i in t) <= 3
    assert max(32128, 21632 + 14336) <= 36000
    assert F(31 * 44 * 8 * 37, 4 * 256**2) < F(155, 100)
    assert F(31 * (352 * 32 + 70 * 32 + 4 * 2048), 256**2) < F(103, 10)
    assert 112 * 155 <= 17400 and 112 * 103 <= 11540
    assert 8 * 114**2 * F(17, 32) ** 2 <= 30000


def trace():
    value = (logup(F(250, 13)) + 1023 * logup(F(250, 219))) / 2
    assert F(69**2, 25) - value > 170 * RATE
    assert 2 * (69 + 17) ** 2 < 15000
    assert F(104000, 128) > 16 * F(428, 10) + 1 + 170 * RATE
    assert 224 * (104000 + 15000 + 8 * 14336 + 36000 + 22 * 56) < TRACE
    assert (1 + u(200)) ** 128 < lower_exp(F(1, 10000))


def ceilfixed(x):
    return F(ceil(x * DEN), DEN)


def root(x):
    a = isqrt(x.numerator * DEN**2 // x.denominator)
    return F(a, DEN)


def lg(x):
    return ceilfixed(logup(ceilfixed(x)))


def levels():
    previous = 0
    for g, d, b, _, _ in GRADES:
        if g not in INTERVALS:
            continue
        size = 4 if g <= 45 else 2 if g <= 120 else 1
        value = 0
        for i in range(1, size + 1):
            a = alpha(d, b, i)
            h = sum(
                upper(-a * k * k) * P / (16 * sin_range(2 * k)[0]) for k in range(1, 15)
            )
            v = h**i * F(comb(size, i) * factorial(i), size**i)
            while F(value, 1000) ** i < v:
                value += 1
        yield previous, 8 // size, F(value, 1000)
        previous = g
    assert previous == 180


@cache
def middle(c, q, mu, k, beta):
    delta = c - 4760 * k - F(mu * mu, q)
    assert delta > 0
    x = (114 * beta) ** 2 / (q * delta)
    x = ceilfixed(x)
    y = root(x) + F(1, DEN)
    p = F(1773, 1000)
    assert p * p > F(22, 7)
    t = min(p, 2 * y * (1 - x / 3 + x * x / 10))
    radial = 1 + y * upper(x) * (p + t)
    return 8 * q * (lg(c / delta) + lg(radial)) + F(1, 500)


@cache
def top(c, q, prior):
    a = F(30000)
    values = []
    for h in (1, 2, 4, 6, 8):
        for i in range(4, 16):
            t = F(c * i, 20)
            v = 2 * (174 + h * 1154)
            if t <= v:
                continue
            r = lg(t / (t - v)) + (16 * q - 1) * lg(t / (t - 348))
            values.append(r / 2 + a / (c - t) - prior * LO * F(h - 1, h))
    return min(values)


@cache
def moment(c, q, mu, prior, k, beta):
    amount = middle(c, q, mu, k, beta) + top(c, q, prior)
    amount += 11 * (q * lg(F(c, c - 4760)) + F(mu**2, c - 4760))
    amount += F(22 * mu**2 + 8000 * (11 if q == 1 else 24), c)
    return ceil(amount * DEN)


@cache
def gain(n, q, c):
    d = n * n / V
    t = TRACE
    l = F(9, 5) if q == 1 else F(9, 8)
    return int(2 * DEN * root((d - t - t * logup(d / t)) / (2 * l * c)))


def footprint(fixed, prior, k, beta):
    value = F(0)
    for n, e in bins():
        if not n:
            continue
        for m, q, mu, cap in [
            (1, 1, 57, fixed),
            (63, 1, 17, fixed),
            (16, 4, 57, 1485000),
        ]:
            s = max(
                gain(n, q, c) - moment(c, q, mu, prior, k, beta) - ceil(F(cap * DEN, c))
                for c in range(20000, 130001, 2000)
                if c > 4760 * k + mu**2
            )
            assert s > 0
            bits = s * 10**6 // (DEN * 693148)
            value += m * u(bits + e)
    return value


def check():
    assert upper(LO) < 2 < lower_exp(RATE)
    assert upper(F(-258, 10)) * 128 < F(1, 10000)
    assert max(1433330, 598104 + 818006) <= 1440000
    assert max(1484231, 616696 + 818745) <= 1485000
    main = F(0)
    for gr in levels():
        term = 64 * footprint(1440000, *gr) + 448 * footprint(1120000, *gr)
        main += term
        print("grade", *gr, "in units 2^-134", float(term * 2**134), flush=True)
    print("main", float(main * 2**134))
    eta = F(2**32, 2**32 - 99)
    assert eta ** (2047 + 8 * 255 + 5 * 128) < F(1001, 1000)
    a = F(101, 100)
    err = 18 * 512 * (u(178) + a * a * (u(180) + u(181) + u(3800) + 2 * u(170)))
    total = u(145) + a**6 * F(105, 100) * (a**2 * main + err)
    print("total in units 2^-134", float(total * 2**134))
    assert total < u(136)


if __name__ == "__main__":
    geometry()
    trace()
    check()
