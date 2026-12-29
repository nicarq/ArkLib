"""A second moment for the upper frequencies of one T₂ plane under the digit grid."""

import itertools
from collections import Counter
from functools import cache
from math import ceil, floor

from certificate import F, M, P, cos_range, root_up, sin_range, up

GRID = 10**9
FIRST = 40
PRICE_BITS = 20
POWER = 55
VALUES = range(-8, 8)
SINGLE = Counter(abs(x) for x in VALUES)
PAIR = Counter((abs(x + y), abs(x - y)) for x, y in itertools.product(VALUES, repeat=2))
OCCUPANCY = [(i, j, i.bit_count() + j.bit_count()) for i in range(4) for j in range(4)]


def product(x, y):
    a, b = x
    c, d = y
    return a * c - b * d, a * d + b * c


@cache
def basis(q):
    assert F(957, 1000) <= q < 1
    return [((q ** (-a) + q**a) / 2, (q ** (-a) - q**a) / 2) for a in range(17)]


def approx(interval, scale):
    low, high = interval
    a = floor(GRID * low * scale / P)
    assert ceil(GRID * high * scale / P) <= a + 1
    return a


def entries(q, j):
    z = []
    for a, (ch, sh) in enumerate(basis(q)):
        x = approx(cos_range(j * a), ch)
        y = approx(sin_range(j * a), sh)
        assert 100 * (x * x + y * y) <= 160 * GRID**2 and ch <= F(126, 100)
        z.append(
            (
                (GRID**2, 0),
                (x * GRID, y * GRID),
                (x * GRID, -y * GRID),
                (x * x + y * y, 0),
            )
        )
    return z


def averages(z):
    single = [0] * 3
    pair = [0] * 5

    def magnitude(x, y, n):
        return up(root_up(x * x + y * y), n * GRID**3) + 24

    for i in range(4):
        x = y = 0
        for a, w in SINGLE.items():
            b, c = z[a][i]
            x += w * b
            y += w * c
        single[i.bit_count()] += magnitude(x * GRID**2, y * GRID**2, 16)
    for i, k, h in OCCUPANCY:
        x = y = 0
        for (a, b), w in PAIR.items():
            u, v = product(z[a][i], z[b][k])
            x += w * u
            y += w * v
        pair[h] += magnitude(x, y, 256)
    return single, pair


def radius_pass(s, p, v):
    def at(t):
        return sum(u * v**j * 20 ** (len(t) - j - 1) for j, u in enumerate(t))

    return (
        at(s) ** 32 * at(p) ** 48 * (1 << POWER)
        <= (1 << 196) * v**62 * 20**194 * GRID**80
    )


def verify(q):
    for j in range(FIRST, M // 2 + 1):
        s, p = averages(entries(q, j))
        assert any(
            radius_pass(s, p, v) for v in (15, 13, 17, 11, 20, 9, 24, 7, 28, 32, 40)
        ), (q, j)


def prices():
    values = {F(10000 - s, 10000) for s in range(100, 431, 5)}
    assert 512 * len(values) < 2**16
    for n, d in [(4, 4), (5, 17)]:
        assert n * POWER - 4 * d - 2 * PRICE_BITS - 16 >= 148
    assert cos_range(FIRST)[1] * 25 < 24 * P + P // 2
    assert 2 * F(957, 1000) * (1 - F(cos_range(FIRST)[1], P)) >= F(1, 25)
    return sorted(values)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    slopes = prices()
    for q in slopes:
        verify(q)
    print(
        "verified",
        len(slopes),
        "tilts",
        M // 2 + 1 - FIRST,
        "high frequencies per tilt, second moment <= 2^-",
        POWER,
    )
