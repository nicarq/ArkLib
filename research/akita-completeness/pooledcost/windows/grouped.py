from fractions import Fraction as F
from functools import cache
from math import ceil

import early_quotes as prices
from early_quotes import bound, cp, pm, t


def layers(j):
    return tuple(i // 80 for i in range((j - 240) % 512, 2400, 512))


def starts():
    return (0, 4, 5, 6, 7)


def touched(b):
    return {
        r
        for r in range(60)
        if 15808 + 128 * r < 1024 * (b + 1) and 15808 + 128 * (r + 1) > 1024 * b
    }


def maximum_missing(a):
    return max(
        sum(bool(a & {s + 8 * k, s + 4 + 8 * k}) for k in range(7)) for s in starts()
    )


def audit():
    candidates = {12, 13, *range(16, 23)}
    for j, i, _ in pm.columns():
        lay = layers(j)
        assert len(lay) == t.M[i]
        assert len(set(lay) & candidates) <= 2
        possible = [b for b in lay if b in range(16, 23)]
        assert all(
            maximum_missing(touched(b) | touched(c)) > 2
            for b in possible
            for c in possible
            if b != c
        )
    for a in (set(range(32)), set(range(32, 60))):
        assert maximum_missing(a) > 2
    for b in (12, 13):
        layers0 = layers(8 * b)
        assert set(layers0) & candidates == {17}
        assert len(layers0) == 4
        for j in range(8):
            assert layers(8 * b + j) == layers0
        for k in range(4):
            u = (8 * b - 240) % 512 + 512 * k
            assert u % 8 == 0 and u + 7 < 2320
    print("physical layers verified, 512 columns, 2 weak blocks")
    p = t.P[1]
    for k, d in enumerate([2933, 1794, 1182, 768, 456, 207, -2], 2):
        for u in range(2925, 14337):
            if d > 0:
                assert (k - 1) * p[min(14336, u + (3 * d + 3) // 4)] <= 7 * (
                    p[u - 1] - 1
                )
    print("three active layers preserve weak code bounds")
    for j in range(512):
        middle, high, intact = cp.choices(j)
        assert len(middle) == len(high) == 7 and len(intact) >= 6
        assert intact <= high
        assert min(middle) in starts() and min(high) in starts()
    print("all pair indices checked")


@cache
def mode_profile(count, parts, mass_low, strict):
    total = F()
    for j, i, (counts, base, dense) in pm.columns():
        if count < 0:
            hist = list(pm.full.shape(171 * (j - 2) % 512))
            hist[6] += 16
            assert sum(hist) == 50
            key = (5, tuple(hist))
        else:
            c = max(0, count + len(cp.choices(j)[2]) - 7)
            h = 0 if c == 0 else -(-c // parts)
            groups = (10 + 2 * h,) + (2,) * (c - h) + (1,) * (14 - 2 * c - dense)
            assert sum(groups) + dense == 24
            key = (counts, groups, dense, (count, parts), (count, parts))
        weak = j // 8 in (12, 13)
        total += prices.value(i, key, weak)
    print(
        "mode",
        count,
        parts,
        "minimum energy",
        mass_low,
        "active",
        strict,
        "columns",
        ceil(total),
        flush=True,
    )
    return total


def run():
    assert __debug__
    audit()
    print(
        "whole guard", *(ceil(10**6 * pm.norms(0, flag)[24]) for flag in (False, True))
    )
    surcharge = bound.surcharge()
    loss = bound.exceptions()
    for lo, cases in (
        (1025, [(-1, 0), (4, 1), (5, 1), (5, 2), (6, 2), (7, 7)]),
        (1537, [(5, 1), (5, 2), (5, 3), (6, 2), (6, 4), (6, 5), (6, 6), (7, 7)]),
        (2050, [(5, 1), (5, 2), (6, 2), (7, 7), (6, 6), (7, 1)]),
    ):
        bound.LOW = lo
        bound.knots.cache_clear()
        prices.value.cache_clear()
        for n, k in cases:
            strict = lo == 2050
            extra = surcharge + loss
            result = mode_profile(n, k, lo, strict)
            print("with exceptions", ceil(result + extra), "ppb", flush=True)


if __name__ == "__main__":
    run()
