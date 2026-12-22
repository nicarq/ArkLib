import hashlib
import json
import os
from fractions import Fraction as F
from math import ceil
from pathlib import Path

from tariffs import BLOCKS, Q, coeff, cost, d, h, p, root


def count_grid():
    v = [1]
    for j in range(128):
        step = 1 if j % 4 == 0 else 2
        t = [0] * (len(v) + 64 * step)
        for digit in range(-8, 8):
            dx = step * digit**2
            for index, n in enumerate(v):
                t[index + dx] += n
        v = t
        if j == 63:
            yield t
    yield v


def inventory():
    levels, prices, order = json.loads(Path(os.environ["TARIFF"]).read_text())
    assert (
        hashlib.sha256(json.dumps([levels, prices]).encode()).hexdigest()
        == "1b403d6fc1592cc5ae09974e4ec02e137c8ceafaa568f48a6db9476aaca4c73c"
    )
    assert order == [0] * 80 + [1] * 160 + [2] * 32 + [3] * 240
    return prices, order


def known():
    prices, order = inventory()
    v = {}
    for step, grid in zip([2, 1], count_grid()):
        for i, tab in enumerate(prices):
            m = F(sum(tab[step * t] * n for t, n in enumerate(grid)), sum(grid))
            mu = ceil(m)
            v[i, step] = F(
                sum((tab[step * t] - mu) ** 2 * n for t, n in enumerate(grid)),
                sum(grid),
            )
            assert tab[0] < mu
    out = 0
    wh = sp = 0
    for b in range(30):
        n = (
            (3 if b in (0, 3) else 2)
            if b in BLOCKS
            else 10
            if b in (12, 13, *range(16, 23))
            else 4
            if b in range(23, 29)
            else 0
        )
        if not n:
            continue
        wh += n
        bands = [order[(3312 + 80 * b + 8 * j) % 512] for j in range(10)]
        var = sum(sorted([8 * v[i, 1] for i in bands], reverse=True)[:n]) + 8 * n * (
            8 * n - 1
        )
        out += h * root(var) / 2
        if b in BLOCKS:
            sp += 1
            var = max(8 * v[i, 2] for i in bands) + 56
            out += h * (root(var) / 2 + 8)
    assert wh == 132 and sp == 8
    return out * d * F(Q, Q - 99 * 1280)


def windows():
    w = F(20567920217, 46095619198) + F(32574022025, 46095619198) - 1
    return (F(1736226 - 1139067, 10**9) - w * (p - 3 * cost / 16)) / (2 * cost)


def envelope():
    A = [56271646, 27774593, 11902741, 10903321]
    B = [388, 207, 296, 292]
    for i in range(4):
        c = coeff(i)[0]
        for e in range(14337):
            y = e - 4816
            assert sum(
                t * y**j * 400 ** (4 - j) for j, t in enumerate(c)
            ) <= 1000 * 400**4 * (A[i] + B[i] * y**2)
    _, order = inventory()
    a = b = rows = 0
    for block in (*BLOCKS, 6, 7, 8, 9, 14, 15, 29):
        n = 4 if block in BLOCKS else 10
        bands = [order[(3312 + 80 * block + 8 * j) % 512] for j in range(10)]
        a += sum(sorted([8 * A[i] for i in bands], reverse=True)[:n])
        b += sum(sorted([8 * B[i] for i in bands], reverse=True)[:n])
        rows += n
    assert rows == 102
    return a, b


if __name__ == "__main__":
    k = known()
    w = windows()
    ua = F(7399765, 10**9)
    print("known normalized positive ppb", ceil(k * 10**9), "windows", ceil(w * 10**9))
    base = 1 + 5 * (k + w + ua) + F(5, 2**76)
    print("multiplier intercept ppb", ceil(base * 10**9))
    a, b = envelope()
    print("squared energy intercept", a, "weights", b)
    t = F(200, 199) * h * F(5, 3)
    z = F(15037, 25000)
    c = 6
    S = 512 * 10**9
    bias = S - z * F(S + 62000000000, c)
    budget = F(5000000001, 5000000000) * (196750041897 + 62000000000) + (
        S + 62000000000
    ) * F(220, 10**12)
    for variance in (157352, 300000, 500000, 1000000):
        upper = base + 5 * h * (a + b * variance)
        print(
            variance,
            "mean multiplier ppb",
            ceil(upper * 10**9),
            "response ppb",
            ceil(10**9 * t * (bias * upper + 5 * z * budget / c)),
        )
