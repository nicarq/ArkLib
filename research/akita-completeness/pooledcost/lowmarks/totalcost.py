from functools import lru_cache

import stronger as U


@lru_cache(None)
def score(b, eight, lo, mid, e1, tag):
    bands = [
        (v, m)
        for v, m in U.bands(eight, int(b >= 2 or eight))
        if v not in [2065, 2266, 3944]
    ]
    charges = [
        (9519, lo),
        (9333, U.TAIL if tag else 0),
        (8231, e1),
        (7801, mid),
        (3944, U.E109),
        (4236, U.CORE),
        (6042, U.Q1),
        (1812, U.PARTIAL),
        *bands,
        (1888, U.mask(range(6, 10))),
        *U.coverage(b, eight),
    ]
    left = U.ALL
    gain = 0
    for v, m in sorted(charges, reverse=True):
        gain += 16 * v * (m & left).bit_count()
        left &= ~m
    return gain
