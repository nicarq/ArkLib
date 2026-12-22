from functools import cache

import activity_price as core
from activity_price import FEES, band, quote
from assembly_base import A1, group
from levels import COUNTS, DECREASE, RANGE
from place_budget import exact_one, tighter

assert __debug__


def index(q):
    global data
    data = q


@cache
def cells(cap, U, t, j, k, mark, num):
    x = [10**16] * len(FEES)
    hard = 10**16
    for h in RANGE[1:]:
        if h < cap:
            continue
        if num >= 0 and not mark:
            for r, w, c, v in data[h, j]:
                x[r] = min(x[r], w * U + c[num] - v * DECREASE * (t - COUNTS.get(h, 0)))
        if h == next(level for level in RANGE[1:] if level >= cap) or mark:
            if mark or k == 2 or t >= COUNTS.get(h, 0):
                for r, v in enumerate(quote((h, U), j, k, mark)):
                    x[r] = min(x[r], v)
            hard = min(
                hard,
                *(
                    z + b * U
                    for p, b, z in core.menu[h, j, mark, 0 if mark else k, "hard"]
                ),
            )
    assert min(x) < 10**16 and hard < 10**16
    return tuple(x), hard


@cache
def narrow_price(A, b, a, flag, case, sole):
    q = []
    hard = 0
    for v in range(16):
        j = (3 * (16 * a + v)) % 512
        p = (171 * (j - 2)) % 512
        spec = exact_one(A, b, sole, p) if case == 1 else tighter(A, b, False, p)
        k = 2 if a == 8 else 0
        start = -1 if k == 2 else (v - 2 * (b + 6)) % 16 if case == 1 else case + 14
        r, t = cells(*spec, band(j), k, flag, start)
        q.append(r)
        hard += t
    return tuple(sum(x) for x in zip(*q, strict=True)), hard


@cache
def extra(A, b, x, flag, kind, gain, case, sole):
    old = group(A, False, b, x, flag, kind, gain)
    q, hard = narrow_price(A, b, x % 32, flag, case, sole)
    if kind == 9:
        return min(old, hard)
    restricted = x ^ 32 in A1 and gain == A1[x ^ 32]
    return min(
        old,
        *(
            z + 16 * (14336 - gain) * r
            for z, r in zip(q, FEES, strict=True)
            if not restricted or r <= 20000
        ),
    )
