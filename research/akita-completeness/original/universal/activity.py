import sys
from pathlib import Path

sys.path.extend(
    str(Path(__file__).resolve().parents[1] / f) for f in ("l3", "terminal")
)
from functools import cache
from math import log

from linearcombo import cov, images, s, schur
from rawcaps import bins, hconst
from rawlinear import (
    B,
    F,
    a,
    ceil,
    ex,
    grid,
    logup,
    m2,
    opening,
    polynomial_log,
    suffix,
    up,
)
from renyiphase import scores

assert __debug__
L = F("1.5")
w = F(".40")
r = F(".20")
from sixphase import profiles


@cache
def part(t, n):
    K = t / (1 - 2 * t * F(".0081"))
    T = F(".255") * F(27 + 16 * n, 1067)
    assert K > 0
    return K * F(".17") + min(
        K * (F(".319") / (1 - p) + (F(".345") + T) / (p - K * T))
        for p in (F(j, 100) for j in range(1, 100))
        if p > K * T
    )


@cache
def zprice(t, n):
    out = []
    for j in range(11, 51, 2):
        f = F(j, 100)
        y = t / F(9, 16) / f
        for i in range(38, 85, 4):
            g = F(i, 100)
            tilt = F(ceil(4 * y / g**2), 4)
            e = F(".01028") * F(n + 45, 110)
            if tilt >= 25 or (1 - g) ** 2 <= y * e or t / (1 - f) > 3:
                continue
            z = y * e / ((1 - g) ** 2 - y * e)
            out.append(
                (1 - f) * part(t / (1 - f), n)
                + f * (g * polynomial_log(tilt) + (1 - g) * z)
            )
    return up(min(out))


@cache
def scalarlog(x):
    trial = ceil(10**7 * log(float(x))) + 1
    assert x >= 1 and ex(F(-trial, 64 * 10**7)) ** 64 * x <= 1
    return F(trial, 10**7)


def phi(x):
    assert 0 < x < 1
    return scalarlog(1 / (1 - x)) / x


@cache
def hblocks(n):
    op = 1750 * 10**6 + 256 * 28 * 106260 * (1 + n)
    vals = [
        (F(j, 100), 64 * 1250 * 10**6 * scalarlog(F(100, 100 - j)))
        for j in (35, 50, 65, 78, 87, 92, 95, 97, 98, 99)
    ]
    out = []
    for k, (high, low) in enumerate(bins(), 1):
        y = F(".525") * min((k * op + q) / u for u, q in vals)
        high = min(
            high,
            min(ceil((917504 * hconst(b) + y) / b) for b in range(42000, 65001, 500)),
        )
        out.append((high, low))
    return out


def high_table(v, h, f, O, Z, D, k0, k1, n):
    d = max(0, 60 - n)
    x = 2 * a * s * (1252 * 10**6 - 5760000 * d) / h
    y = x * (1 + 1 / D)
    total = 0
    for k, (hz, lz) in enumerate(hblocks(n), 1):
        if not k0 < k <= k1:
            continue
        p = 2 * a * s * (lz + 112 * hz) / v
        q = 2 * a * s * (3170 * 10**6 - 45840000 * (65 - n)) / v
        b = max(51500, ceil(y + p * (1 + 1 / Z) + q * (1 + 1 / O)))
        m = (
            s
            * (
                224 * 1024 * hconst(b)
                + F("58.8") * (80300000 - 687165 * d) * phi(x / b)
            )
            / b
        )
        m += (
            s
            * F("58.8")
            * (99800000 + hz - 458752 * (65 - n))
            * phi((p + q) / (b - y))
            / (b - y)
        )
        delta = m / (f * v) + min(0, F("1.694") - k)
        total += ex(delta / 64) ** 64
    return up(v * f * (logup(max(1, total * ex(F(80, 64)) ** 64)) - 80))


@cache
def variance():
    U, _, C, _, _ = scores(L)
    return 1024 * (ex(C / w) - 1 - C / w) * U**2 / C**2 / F("1.265")


def fees(v, h, f, O, Z, D, n, use):
    t = a * L**2 / 2
    to = t * (1 + O) / v**2
    to0 = t * (1 + O) / (v * (v + r * (1 + O)))
    to15 = t * (1 + O) / (v * (v + r * F(43, 64) * (1 + O)))
    tz = t * (1 + Z) / (v * (v + r * F(42, 64) * (1 + Z)))
    td = t * (1 + D) / (v * h)
    tde = t * (1 + D) / (v * (h + w * (1 + D))) if not use else td
    raw = t * (1 + D) / (h * h)
    z = variance()
    assert z < 6
    delta = F(".45")
    donor = t * delta**2 * 5 * m2 / (w * (1 - z / 6))
    g = F(85, 4) * 16 * 128 * B / 1024
    assert 2 * raw * g < 1
    donor += 5 * h * raw * ((1 - delta) ** 2 * m2 + 2 * g) / (1 - 2 * raw * g)
    late = h * grid(F(10, 16) * raw)
    rem = (9 * to15 + min(112, 2 * n) * tde + 9 * td) / 16
    assert grid(2 * rem) < 60
    early = v * (grid(rem) + suffix(F(13, 16) * td))
    opener = v * (
        opening((max(0, n - 1) * to0 + 2 * to + to15) / 67, 67) + F(".25") * to
    )
    response = v * (1 - f) * zprice(tz / (1 - f), n)
    return up(opener + response + late + early + donor)


def strategy(n, i):
    opts = {
        65: [
            (100, 100, 100, 8),
            (185, 85, 135, 60),
            (125, 100, 85, 26),
            (195, 125, 165, 48),
        ],
        60: [
            (95, 95, 95, 8),
            (235, 75, 135, 60),
            (105, 100, 95, 22),
            (215, 115, 155, 48),
        ],
        55: [
            (95, 85, 85, 10),
            (185, 85, 115, 58),
            (105, 100, 95, 12),
            (205, 115, 125, 48),
        ],
        50: [
            (95, 75, 95, 8),
            (215, 75, 125, 58),
            (100, 100, 95, 8),
            (175, 115, 115, 48),
        ],
        45: [
            (95, 65, 100, 8),
            (205, 75, 100, 60),
            (100, 85, 100, 8),
            (185, 105, 105, 50),
        ],
        40: [(75, 65, 100, 8), (155, 75, 95, 60), (105, 75, 95, 8), (155, 105, 95, 50)],
        35: [(95, 55, 95, 8), (135, 75, 85, 60), (85, 75, 95, 8), (135, 100, 95, 50)],
        30: [(75, 55, 95, 8), (105, 75, 85, 60), (85, 65, 100, 8), (115, 95, 95, 52)],
        25: [(55, 55, 95, 8), (105, 65, 95, 62), (65, 65, 95, 8), (95, 95, 85, 52)],
        20: [(85, 45, 95, 8), (85, 65, 85, 62), (85, 55, 95, 8), (95, 85, 85, 54)],
    }
    k = max(20, 5 * ((n + 2) // 5))
    return opts[k][2 * i : 2 * i + 2]


def phase(n, use):
    if not use:
        return F(22 * profiles[0][0] + 21 * (profiles[1][0] + profiles[2][0]), 64000)
    h = 65 - n

    def line(m, d):
        return max(y - (21 - i) * d for i, y in enumerate(profiles[m]))

    extra = min(6, h)
    x = min(7 * line(0, d) + (3 * h + extra) * d for d in (830, 903, 1023, 1024))
    y = min(
        7 * (line(1, d) + line(2, d)) + (5 * h - extra) * d
        for d in (608, 609, 643, 644, 752, 774, 775)
    )
    return F(22 * x + 21 * y, 7 * 64000)


@cache
def base(i):
    h = [F(".60"), F(".54")][i]
    u = 1 - w - h
    t, K = cov(w, L)
    assert K / r < 120
    cost = (
        s * (1024 * 9632 + 4816 * (1904 + 240) + 224 * 192 + 56 * 496)
        - F("104.64")
        + F(".013")
        + schur.opening(s)
    )
    if u:
        cost += u * images(2 * s / u, 7)
    return cost + t


def result(nlo, n, i):
    h = [F(".60"), F(".54")][i]
    use = nlo >= 21
    v = w + h - r
    p = phase(nlo, use)
    cost = base(i) + r * (F(".071") + p)
    total = 0
    for args, (k0, k1) in zip(strategy(n, i), [(0, 24), (24, 110)]):
        O, Z, D, f = [F(x, 100) for x in args]
        assert min(O, Z, D, f) > 0 and f < 1
        a0 = high_table(v, h, f, O, Z, D, k0, k1, n)
        extras = fees(v, h, f, O, Z, D, n, use)
        total += ex((a0 + extras) / (v * 32)) ** 32
    return cost + v * (logup(total) + F(".05"))


if __name__ == "__main__":
    assert 32 * 818745 * 7 >= 4 * 45840000
    assert 32 * 14336 == 458752
    assert 2 * 128 * 22500 == 5760000
    hits = [
        sum(
            (16384 <= j < 23552) and (j % 1024) // 16 % 3 == 0
            for j in range(15808 + 128 * t, 15808 + 128 * (t + 1), 16)
        )
        for t in range(65)
    ]
    assert max(hits) == 4 and hits.count(4) == 6
    assert 21 * 775 <= 22 * 830
    assert F(2**32, 2**32 - 99) ** 2048 < ex(F(".00005"))
    assert profiles[0][0] > 0
    for n in range(20, 66):
        x, y = (result(n, n, i) for i in (0, 1))
        assert (x + y) / 2 < F("13.40") and x < F("12.30")
        print(n, float(x), float(y), float((x + y) / 2), flush=True)
