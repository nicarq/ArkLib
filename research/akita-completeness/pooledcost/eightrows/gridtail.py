from fractions import Fraction as F
from functools import cache
from math import ceil

from groups import (
    CELLS,
    HALF,
    REF,
    TARIFF,
    grid,
    half,
    moments,
    placements,
    scale,
    whole,
)

STEP = 100000
LIMIT = 6000
UNIT = 1 << 64
WIDTH = 17


def mul(a, b):
    assert sum(a) * sum(b) < 1 << (8 * WIDTH)
    x = int.from_bytes(b"".join(y.to_bytes(WIDTH, "little") for y in a), "little")
    y = int.from_bytes(b"".join(z.to_bytes(WIDTH, "little") for z in b), "little")
    raw = (x * y).to_bytes(WIDTH * (len(a) + len(b) - 1), "little")
    return tuple(
        (int.from_bytes(raw[j : j + WIDTH], "little") + UNIT - 1) // UNIT
        for j in range(0, min(len(raw), WIDTH * LIMIT), WIDTH)
    )


@cache
def plane(kind, i):
    if kind == "whole":
        raw, den, hist = TARIFF[i], 1000, whole
    else:
        assert kind == "half"
        raw = [scale(2 * j - 4816, HALF[i]) for j in range(len(half))]
        den, hist = 10**6 * 400**4, half
    assert min(raw) >= 0
    div = den * 512 * CELLS[i]
    w = [0] * (LIMIT + 1)
    for z, n in zip(raw, hist, strict=True):
        j, r = divmod(STEP * z, div)
        if j < LIMIT:
            w[j] += n * (div - r)
            w[j + 1] += n * r
    norm = div * sum(hist)
    return tuple((k * UNIT + norm - 1) // norm for k in w[:LIMIT])


@cache
def powers(kind, i, n):
    if n == 1:
        return plane(kind, i)
    return mul(powers(kind, i, n // 2), powers(kind, i, n - n // 2))


@cache
def grid_sum(kind, p):
    i = p[0]
    n = p.count(i)
    assert tuple(sorted(p)) == p
    law = powers(kind, i, 8 * n)
    if n < len(p):
        law = mul(law, grid_sum(kind, p[n:])[0])
    offset = sum(F(8 * REF[k], 10**6 * 512 * CELLS[k]) for k in p)
    return law, offset


@cache
def quote(kind, p, share):
    w, offset = grid_sum(kind, p)
    mass = area = 0
    cutoff = ceil((1 - share) * UNIT)
    for j, q in enumerate(w):
        mass += q
        if mass >= cutoff:
            break
        area += mass
    assert mass >= cutoff
    threshold = F(j, STEP) - offset
    fee = moments(kind, p)[1] - threshold + F(area, UNIT * STEP)
    assert threshold >= 0 and fee >= 0
    return threshold, fee


def main():
    opts = sorted({(k[1], p) for k in grid for p in placements(k)})
    print(
        "grid cases, step denominator, cutoff, probability denominator",
        len(opts),
        STEP,
        LIMIT,
        UNIT,
    )
    print("kind, placement, threshold billionths, hinge trillionths")
    for kind, p in opts:
        t, f = quote(kind, p, F(241, 10**6))
        print(kind, "".join(map(str, p)), ceil(t * 10**9), ceil(f * 10**12))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
