import json
import sys
from array import array
from bisect import bisect_right
from fractions import Fraction as Q
from functools import cache
from math import factorial
from pathlib import Path

import vectorprice as v
from open8 import GROUP
from ordinary174 import FIXED, MAX_PLANE
from outputtest import unconditional
from rawface import eta, q
from sorttile import tile
from spectralbill import UNIT, up
from tier174 import region, setup, tilts

assert __debug__

BUDGET, OPTIONS = v.cap(1, 0)


@cache
def table(n, zone, k, width, d, c, h):
    price = setup(zone)[1] if n else unconditional
    return price_table(price, k, width, d, c, h)


def price_table(price, k, width, d, c, h):
    pen = [
        int(c * UNIT * max(0, 50 * i - 49 - width * h) ** d)
        for i in range(up(width * 14336 + 717, 50) + 1)
    ]

    @cache
    def cost(y):
        return max(price(k, y + j) - p for j, p in enumerate(pen))

    @cache
    def curve(y):
        return v.chain((b, cost(y + u)) for b, u in OPTIONS)

    @cache
    def pieces(y):
        b, slopes = curve(y)
        keys = []
        active = [(b, 0)]
        for gain, t in slopes:
            prev, s = active[-1]
            active.append((prev + gain, s + t))
            assert 0 < t < 2**32
            keys.append(-((gain << 64) // t))
        return keys, active

    def val(y, num, den):
        if num < 0:
            return cost(y)
        keys, active = pieces(y)
        ix = bisect_right(keys, -((num << 64) // den))
        b, s = active[ix]
        return b * den - s * num

    def dual(ys):
        _, slopes = v.parts(curve(y) for y in ys)
        b = BUDGET
        for gain, t in slopes:
            if b <= t:
                return gain, t
            b -= t
        return 0, 1

    return cost, val, dual


def layer(vals, caps):
    idx = sorted(range(8), key=vals.__getitem__, reverse=True)
    total = old = mask = 0
    for i in idx:
        mask |= 1 << i
        total += vals[i] * (caps[mask] - old)
        old = caps[mask]
    return total


def price_tile(base, op, caps, tab):
    cost, val, dual = tab
    m = [caps[1 << j] for j in range(8)]
    if op and op != GROUP and any(op):
        return tile(
            lambda _, y: cost(y), 0, [x + 50 * y for x, y in zip(base, m)], [op]
        )
    y = [up(b, 50) for b in base]
    if op == GROUP:
        options = {
            dual([x + min(a, b) for x, b in zip(y, m)])
            for a in (0, caps[-1] // 8, max(m))
        }
    else:
        options = {(-1, 1)}

    def bound(num, den):
        t = num * BUDGET if num >= 0 else 0
        slopes = []
        for i, b in zip(y, m):
            f = [val(j, num, den) for j in range(i, i + b + 1)]
            slope = up(f[-1] - f[0], max(b, 1))
            slopes.append(slope)
            t += max(x - j * slope for j, x in enumerate(f))
        return up(t + layer(slopes, caps), den)

    return min(bound(*key) for key in options)


def score(e, op, hs, n, width, d, c, h):
    omitted = primary(n)
    total = 0
    for z in range(64):
        g = set(range((z - 30) % 64, 300, 64))
        k = len(g & omitted)
        base = [
            (sum(e[r] for r in range(j, 3072, 512) if r % 3 == 0) if width == 2 else 0)
            + 224 * (80 <= j < 272)
            + MAX_PLANE * (j < 240 and z not in op)
            + sum(e[3312 + 8 * i + j % 8] for i in g - omitted)
            for j in range(8 * z, 8 * z + 8)
        ]
        caps = [(s + 49 * i.bit_count()) // 50 for i, s in enumerate(hs[z])]
        total += price_tile(
            base, op.get(z), caps, table(n, region(z) if n else 0, k, width, d, c, h)
        )
    return (Q(total, UNIT) + fee(n)) / 512


FACETS = (
    (9, 5632, 17856, 412672),
    (7, 6144, 11840, 347136),
    (39, 38400, 84032, 1989632),
    (33, 39936, 71104, 1750528),
)
CASES = [
    (126, 2, 2, 10, 4800, 960),
    (126, 4, 2, 11, 5000, 450),
    (126, 2, 4, 16, 4800, 1700),
    (126, 4, 4, 8, 4750, 950),
    (90, 2, 2, 8, 4800, 1100),
    (90, 2, 4, 8, 4800, 2000),
    (90, 4, 4, 4, 4500, 1275),
    (0, 2, 2, 5, 4800, 1500),
    (0, 2, 4, 4, 4800, 2200),
    (0, 4, 3, 4, 5000, 910),
]


def primary(n):
    return {i for i in FIXED if n == 126 or n == 90 and i < 230}


def fee(n):
    return 154 * sum(Q(1, t) for t in tilts()[: {126: 13, 90: 7, 0: 0}[n]])


def ceiling(q, h, count, center):
    return min(
        h,
        min(
            (a * q + (2 * center * b + 448 * c + d) * count) // d
            for a, b, c, d in FACETS
        ),
    )


def caps(q, h, center):
    return [
        [ceiling(x, h[z][j], j.bit_count(), center) for j, x in enumerate(row)]
        for z, row in enumerate(q)
    ]


def extra(width, d, c, u):
    return c * width * Q(41, 40) * (width + Q(1, 20)) ** (d - 1) * u**d


def check():
    for z in range(-2184, 1912):
        m = ((z + 8) // 16 + 8) % 16 - 8
        h = (z + 136) // 256
        assert all(
            a >= 0
            and 0 <= 40 * b <= d
            and c >= 0
            and a * z * z + b * m * m + c >= d * h * h
            for a, b, c, d in FACETS
        )
    assert 64 * 255 * 2**147 < 2**161
    openings = 120 * (Q(65**2, q**8) + Q(2 * 256 * factorial(8), 2**178) * eta**32)
    assert openings * 2**136 + Q(1, 1024) + Q(1, 2048) < Q(4, 1000)
    assert Q(59, 2**149) + Q(2, 2**319) + Q(3003, 1000) * (
        Q(1200, 2**160) + Q(1, 2**151) + Q(2, 2**154)
    ) + Q(1, 2**148) < Q(1, 2**143)
    assert Q(98, 100) + Q(4, 1000) + Q(1, 128) < Q(992, 1000)
    for n, width, d, k, h, u in CASES:
        assert len(primary(n)) == n
        assert width in [2, 4]
        assert d >= 1
        assert up((2 * 14336 - 2 * h), 40) <= 717
        print(
            n,
            width,
            d,
            h,
            u,
            "allowed residual",
            float(Q(39, 40) - extra(width, d, Q(k, 10 ** (4 * d)), u)),
        )
    tab = table(0, 0, 0, 4, 3, Q(4, 10**12), 5000)
    for y in [100, 330, 570, 620, 750, 900]:
        for p, s in ((0, 1), (288, 1000), tab[2]([y] * 8)):
            assert tab[1](y, p, s) == max(s * tab[0](y + b) - p * x for x, b in OPTIONS)
    assert layer([2, 3, 0, 0, 0, 0, 0, 0], [i.bit_count() for i in range(256)]) == 5


def check_actual(path, e, q, h):
    z = array("i", Path(path).with_name("L2_n0_z.i32").read_bytes())
    if sys.byteorder != "little":
        z.byteswap()
    assert len(z) == 131072
    sq = [
        sum((1 + (i % 4 != 0)) * v * v for i, v in enumerate(z[j : j + 128]))
        for j in range(0, len(z), 128)
    ]
    for t in range(64):
        a = [0]
        b = [0]
        for j in range(8 * t, 8 * t + 8):
            p = 171 * (j - 2) % 512
            a.extend([v + sq[p] + sq[p + 512] for v in a])
            b.extend([v + e[3 * p + 2] + e[3 * p + 1538] for v in b])
        assert all(x <= y for x, y in zip(a, q[t], strict=True))
        assert all(x <= y for x, y in zip(b, h[t], strict=True))


def replay(filename):
    rows = []
    for line in filename.open():
        p, e, op, w, s = json.loads(line)
        check_actual(p, e, w, s)
        rows.append((e, {int(k): x for k, x in op.items()}, w, s))
    assert rows
    for n, width, d, k, h, u in CASES:
        c = Q(k, 10 ** (4 * d))
        out = []
        moments = []
        for e, op, w, s in rows:
            hs = caps(w, s, h)
            r = score(e, op, hs, n, width, d, c, h)
            out.append(r)
            energy = e[1:3072:3] + (e[0:3072:3] if width == 4 else [])
            assert len(energy) == 512 * width
            moments.append(Q(sum(max(0, x - h) ** d for x in energy), len(energy)))
        test = e.copy()
        for i in primary(n):
            test[3312 + 8 * i : 3320 + 8 * i] = [0] * 8
        for i in [0, 1, 2] if width == 4 else [1, 2]:
            test[i:3072:3] = [0] * 1024
        assert score(test, op, hs, n, width, d, c, h) == out[-1]
        limit = Q(39, 40) - extra(width, d, c, u)
        print(
            n,
            width,
            d,
            h,
            u,
            "residual",
            float(max(out)),
            "power mean",
            float(max(moments)) ** (1 / d),
            "passing",
            sum(x <= limit for x in out),
            len(rows),
            flush=True,
        )
        assert max(out) <= limit and max(moments) <= u**d
        table.cache_clear()


if __name__ == "__main__":
    check()
    if len(sys.argv) > 1:
        replay(Path(sys.argv[1]))
