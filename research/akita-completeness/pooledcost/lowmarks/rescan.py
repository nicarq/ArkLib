from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import ceil

from b0mid import middle
from slice_check import budget

from high import high


def put(a, g, y):
    a[g % 64] = max(a[g % 64], y)


def live(a, r):
    for v in range(8):
        put(a, 28 + 8 * r + v, 9519)


@lru_cache(None)
def bit(b, eight):
    a = [0] * 64
    for c in range(153 if b > 1 or eight else 152, 185 if b > 1 or eight else 184):
        put(a, 3 * c, 7188 if eight else 7430 if c in range(153, 184) else 6991)
    slices = range(8) if eight else [b]
    for u in slices:
        nd = Counter((140 * 8 + 3 + 11 * u + j) // 8 for j in range(11))
        for c, w in nd.items():
            top = int(c == max(nd))
            if w >= 2:
                put(a, 3 * c, 9520 - ceil(budget(w, top)[0] + F(14336, 2**199)))
            if w - top >= 3:
                put(a, 3 * c + 1, middle(w - top))
    return a


@lru_cache(None)
def base(i, eight):
    a = [0] * 64
    for g in [
        *range(4),
        12,
        13,
        22,
        23,
        *range(27, 47),
        *range(48, 52),
        *range(53, 64),
    ]:
        put(a, g, 4236)
    put(a, 12, 6042)
    put(a, 13, 6042)
    put(a, 52, 1812)
    put(a, 26, 3944)
    for g in range(6, 10):
        put(a, g, 1888)
    for g, v in [(15, 3582), (18, 4204), (21, 4205)]:
        put(a, g, v)
    for g, v in enumerate(bit(i // 128, eight)):
        put(a, g, v)
    if not eight and i >= 384:
        put(a, 24, 4236)
    for j in range(11):
        r, c = divmod(16768 + 11 * i + j, 256)
        put(a, 3 * c, 9519)
        put(a, 3 * c + 1, 7801)
        put(a, 2 * r, 8231)
        put(a, 2 * r + 1, 8231)
        if r != 109:
            live(a, r)
    return a


def test():
    total = secondary = 0
    q0, q1 = high(4), high(7)
    best = 10**10
    for eight in [True, False]:
        for i in range(256, 384) if eight else range(1024):
            rows = {(16768 + 11 * i + j) // 256 for j in range(11)}
            extra = (
                sorted(set(range(8)) - {min(rows) % 8})
                if eight and len(rows) == 1
                else [-1]
            )
            for free in [True, False]:
                a = base(i, eight).copy()
                if free:
                    for g in range(4, 12):
                        put(a, g, 9333)
                else:
                    live(a, 3)
                    live(a, 4)
                    put(a, 22, 9519)
                for r in range(60):
                    z = a.copy()
                    live(z, r)
                    if r < 55:
                        put(z, 22 if r < 27 else 23, 9519)
                    elif i >= 384 and not eight:
                        put(z, 24, 9519)
                    for j in extra:
                        y = z.copy()
                        if j >= 0:
                            live(y, j)
                        total += 1
                        if 16 * sum(y) > 7133696:
                            continue
                        assert not eight

                        def late(out, x, r=r, i=i):
                            if r and i % 128 >= 3 and x % 128 >= 3:
                                put(out, 52, q0)
                                put(out, 55, q1)

                        x = y.copy()
                        late(x, i)
                        if len(rows) == 1 and min(rows) <= 81:
                            put(x, 24, 9519)
                        put(x, 52, 2966)
                        best = min(best, 16 * sum(x))
                        for j in range(i + 1, 1024):
                            u = base(j, False).copy()
                            if i < 384 and j >= 384:
                                u[24] = 0
                                for w in range(11):
                                    r0, c0 = divmod(16768 + 11 * j + w, 256)
                                    if (
                                        3 * c0 % 64 == 24
                                        or r0 < 109
                                        and (24 - 28 - 8 * r0) % 64 < 8
                                    ):
                                        put(u, 24, 9519)
                                    if (3 * c0 + 1) % 64 == 24:
                                        put(u, 24, 7801)
                                    if 2 * r0 % 64 == 24:
                                        put(u, 24, 8231)
                                put(u, 24, bit(j // 128, False)[24])
                            out = list(map(max, u, y))
                            late(out, j)
                            best = min(best, 16 * sum(out))
                            secondary += 1
    print("independent count", total, secondary, "minimum", best)
    assert total == 226800 and best == 7133696


if __name__ == "__main__":
    test()
