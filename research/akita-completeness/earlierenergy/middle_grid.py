import sys
from collections import Counter
from decimal import Decimal, localcontext
from functools import cache
from math import comb, isqrt
from pathlib import Path

RESEARCH = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(RESEARCH / "digits"))
from spectrum import GRID, cos

B = 10**12
T = 10**4
ENERGY = (
    2,
    5,
    10,
    15,
    20,
    30,
    40,
    50,
    60,
    65,
    70,
    75,
    80,
    85,
    90,
    95,
    100,
    105,
    110,
    120,
)
PROJ = (
    180,
    250,
    310,
    360,
    410,
    460,
    500,
    540,
    570,
    590,
    610,
    630,
    650,
    670,
    690,
    710,
    730,
    750,
    770,
    800,
    850,
)
K = tuple(k for k in range(1, 128) if k % 16)


def up(x, d):
    return -(-x // d)


def sqrt_up(x):
    return isqrt(x - 1) + 1 if x else 0


def cosine(k):
    a, b = cos(k)
    return a * B // GRID, up(b * B, GRID)


def sini(k):
    return cosine(128 - k)


@cache
def exponential(x, d):
    with localcontext() as c:
        c.prec = 45
        v = Decimal(x) / Decimal(d)
        low = v.next_minus().exp().next_minus()
        high = v.next_plus().exp().next_plus()
        return int((low * B).next_minus()), 1 + int((high * B).next_plus())


def logceil(x, d):
    with localcontext() as c:
        c.prec = 45
        y = (Decimal(x) / Decimal(d)).next_plus().ln().next_plus()
        return 1 + int((T * y).next_plus())


def power(x, c, d):
    y = B
    n = (c << 20) // d
    v = x
    for _ in range(20):
        v = sqrt_up(v * B)
    while n:
        if n & 1:
            y = up(v * y, B)
        v = up(v * v, B)
        n >>= 1
    return min(y, B)


def layout():
    signs = [1 if (i**3 + i) % 1031 < 516 else -1 for i in range(1024)]
    bycol = [Counter() for _ in range(256)]
    byrow = [set() for _ in range(110)]
    for i in range(1024):
        for u in range(11):
            r, j = divmod(16768 + 11 * i + u, 256)
            bycol[j][u, signs[i]] += 1
            if signs[i] == 1:
                byrow[r].add(u)
    assert all(len(row) == 11 for row in byrow[65:])
    assert all(c[u, 1] + c[u, -1] == 4 for c in bycol for u in range(11))
    assert max(sum(m == 4 for m in c.values()) for c in bycol) == 5
    assert sum((8 * u) % 11 <= 2 for u in range(11)) == 3
    assert (
        121 * 245 + 5 * 190 >= 124 * 245 and 121 * 245 + 5 * 190 - 23 * 245 >= 101 * 245
    )
    assert (11 * 101 + 3 * 23, 6 * 101) == (1180, 606)


def directions():
    drift = []
    for d in range(1, 128, 2):
        for a in range(16):
            y = [cosine(2 * d * j - 32 * a) for j in range(128)]
            c = [y[i] for i in (*range(16), *range(64, 80))]
            for j in (1, 2, 3):
                for i in range(16):
                    u, v = y[i + 16 * j]
                    l, h = y[i + 64 + 16 * (4 - j)]
                    c.extend(((u - h, v - l), (u + l, v + h)))
            assert sum(max(-l, h) for l, h in c) * 100 <= 87 * 128 * B
            drift.append(-sum(l for l, h in c))
    assert cosine(16)[0] >= 9807 * B // 10000
    return drift


def fourier(r, m):
    return rate_coefficients(2 * r * m)


def rate_coefficients(load):
    values = []
    for x in range(128):
        lo, hi = cosine(4 * x)
        values.append(
            (
                exponential(245 * load * (lo - B), 4000 * B)[0],
                exponential(245 * load * (hi - B), 4000 * B)[1],
            )
        )
    weights = []
    for j in range(65):
        z = 0
        for x, (a, b) in enumerate(values):
            c = cosine(4 * x * j)[1]
            z += max(a * c, b * c)
        weights.append((1 if j in (0, 64) else 2) * up(z, 128 * B))
    assert min(weights) >= 0 and B <= sum(weights) <= B + 1000
    return weights


def kernels():
    d = [B] + [
        min(B, up(B * max(map(abs, sini(16 * k))), 8 * sini(2 * k)[0]))
        for k in range(1, 128)
    ]
    for j in range(1, 128):
        if j % 16 == 0:
            d[j] = 0
    w = [[fourier(r, m) for m in range(1, 5)] for r in range(1, 9)]
    powers = [B] * 128
    for n in range(1, 129):
        powers = [up(x * y, B) for x, y in zip(powers, d)]
        rows = [[powers[k * j % 128] for j in range(65)] for k in K]
        for r in range((n + 15) // 16, min(n, 8) + 1):
            out = []
            for row in rows:
                a, b, c, f = [
                    min(B, up(sum(x * y for x, y in zip(row, t)), B)) for t in w[r - 1]
                ]
                split = up(max(a * c, b * b), B)
                total = up(574 * max(split, f) + 606 * split, 1180)
                out.append(power(total, 1180, 2 * r * n))
            yield n, r, out


def choices(lanes, r):
    z = [1] + [0] * 128
    for _ in range(lanes):
        z = [
            sum(comb(8, i) * z[j - i] for i in range(min(r, j) + 1)) for j in range(129)
        ]
    return z


def energy_coeff(t):
    vals = [exponential(t * x * x, T) for x in range(-8, 8)]
    out = []
    for k in K:
        lo = hi = 0
        for x, (a, b) in enumerate(vals, -8):
            u, v = cosine(32 * x * k)
            lo += min(a * u, b * u)
            hi += max(a * v, b * v)
        out.append(
            up(2 * max(-lo, hi) * max(map(abs, sini(16 * k))), 256 * B * sini(k)[0])
        )
    return up(sum(b for a, b in vals), 16), out


def grid(terms=None):
    layout()
    mu = directions()
    count = {g: [choices(g, r) for r in range(9)] for g in (4, 12, 16)}
    co = {t: (energy_coeff(t), energy_coeff(2 * t)) for t in ENERGY}
    us = {t: a**32 * b**96 for t, ((a, _), (b, _)) in co.items()}
    proj = [0] * 129
    proj[0] = B**256
    amp = [up(B * B, 16 * sini(k)[0]) for k in K]
    for n, r, y in kernels() if terms is None else terms:
        f = up(sum(u * v for u, v in zip(amp, y)), B)
        s = count[16][r][n] - count[16][r - 1][n]
        h = min(
            comb(128, n) * (87 * B // 100) ** n,
            sqrt_up(s * comb(128, n) * (7 * B * B // 8) ** n),
        )
        proj[n] += h * f**n * B ** (256 - 2 * n)
        rows = [
            (
                i,
                count[4][r][i] * count[12][r][n - i]
                - count[4][r - 1][i] * count[12][r - 1][n - i],
            )
            for i in range(max(0, n - 12 * r), min(4 * r, n) + 1)
        ]
        assert sum(m for i, m in rows) == s
        for t, ((a, p), (b, q)) in co.items():
            u, v = [up(sum(x * z for x, z in zip(vec, y)), B) for vec in (p, q)]
            us[t] += sum(
                m * a ** (32 - i) * b ** (96 - n + i) * u**i * v ** (n - i)
                for i, m in rows
            )
    energy = [(t, logceil(u, B**128)) for t, u in us.items()]
    spectral = []
    for t in PROJ:
        drift = sum(exponential(t * j, T * 2 * B)[1] for j in mu)
        gauss = exponential(112 * 85 * t * t, 8 * T * T)[1]
        total = sum(v * t**n * T ** (128 - n) for n, v in enumerate(proj))
        spectral.append((t, logceil(drift * gauss * total, T**128 * B**258)))
    return energy, spectral


if __name__ == "__main__":
    assert __debug__
    print(grid())
