"""Common upper bounds for the one-column T₄ moments and inner signed shell."""

from fractions import Fraction as F
from functools import cache
from math import ceil, log

from shell import columns, tangent
from zprice import N, Q, explow, expower

assert __debug__
RATES = {
    1: (122, 130, 136, 142, 146, 150),
    2: (119, 123, 128, 132, 135, 140),
    3: (114, 120, 126, 132, 138),
    4: (112, 118, 125, 132, 139),
    5: (112, 119, 125, 131, 137),
    6: (112, 118, 124, 130, 136),
    8: (110, 116, 122, 128, 134),
    10: (110, 115, 120, 125, 130),
    12: (108, 112, 116, 120),
    14: (105, 110, 115, 120),
    16: (103, 109, 115, 121),
    20: (100, 106, 112, 118),
    24: (98, 104, 110, 116),
    28: (97, 103, 109, 115),
    32: (96, 102, 108, 114),
    40: (93, 99, 105, 111),
    48: (91, 97, 103, 109),
    54: (89, 95, 101, 107),
    60: (88, 94, 100, 106),
}


def upper(x):
    k = ceil(log(x) * N) + 1
    if k > 0:
        assert x * Q <= explow(F(k, N))
    else:
        assert x * expower(F(-k, N)) <= Q
    return k


@cache
def tangents(loss, r):
    b = F(31 * loss**2 * r, 256 * N)
    assert 0 < b < 1050
    lo = max(1, int(b * F(95, 100)))
    hi = ceil(b * F(118, 100))
    step = max(1, int(b / 65))
    scales = sorted(
        set(range(lo, hi + 1, step)) | ({200} if lo <= 200 <= hi else set())
    )
    return [(s, upper(tangent(loss, F(1000 * s, r)))) for s in scales]


def calculate(pair):
    r, u = pair
    loss = u * 100
    y = columns(loss, r)
    term = tuple(upper(y[i]) for i in (2, 3))
    slopes = tangents(loss, r)
    return (r, loss, term, slopes)


def build(jobs=4):
    import concurrent.futures

    pairs = [(r, u) for r, g in RATES.items() for u in g]
    rows = []
    with concurrent.futures.ProcessPoolExecutor(max_workers=jobs) as pool:
        for v in pool.map(calculate, pairs):
            rows.append(v)
            print(*v[:3], flush=True)
    return rows


if __name__ == "__main__":
    build()
