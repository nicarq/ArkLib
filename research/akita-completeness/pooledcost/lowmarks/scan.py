from functools import lru_cache

import stronger as U
from candidate import stamp


@lru_cache(None)
def fixed(i):
    b = i // 128
    row = U.bands(False, int(i >= 256))
    bands = [(v, m) for v, m in row if v not in [2065, 2266, 3944]]
    return [
        (3944, U.E109),
        (4236, U.CORE),
        (6042, U.Q1),
        (1812, U.PARTIAL),
        (1888, U.mask(range(6, 10))),
        *bands,
        *U.coverage(b, False),
    ]


def status(i, j, r, tag):
    l, m, e = stamp(i)
    c = fixed(i)
    if j >= 0:
        u, v, w = stamp(j)
        l |= u
        m |= v
        e |= w
        c = c + fixed(j)
    if i >= 384:
        c = c + [(4236, 1 << 24)]
    l |= U.W[r % 8]
    if not tag:
        l |= U.W[3] | U.W[4] | (1 << 22)
    if r < 27:
        l |= 1 << 22
    elif r < 55:
        l |= 1 << 23
    elif i >= 384:
        l |= 1 << 24
    return c + [(9519, l), (9333, U.TAIL if tag else 0), (8231, e), (7801, m)]


def value(charges):
    left = U.ALL
    g = 0
    for v, m in sorted(charges, reverse=True):
        g += 16 * v * (m & left).bit_count()
        left &= ~m
    return g
