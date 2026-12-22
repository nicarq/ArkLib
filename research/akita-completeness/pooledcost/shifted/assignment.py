from fractions import Fraction as F
from functools import cache
from math import ceil

from allowance import fees
from expanded import extra, rows, width, worst
from groups import SUM, physical
from halves import error, labels, reserve_by_class
from halves import half as price_half
from hinge import earlier
from ledger import bits, groups, suffix
from schedule import PPB, polynomials
from separation import survival

LOCAL = (5, 5, 5, 5, 5, 5, 3, 4, 4, 3, 5, 5)


def bounds():
    costs = suffix()
    caps = {}
    print("block, deficit, two-component exponent, split upper counts")
    for b, limit in enumerate(LOCAL):
        j, h = groups(b)
        a, d = costs.get(b, (0, 0))
        both = bits(j, h, a, d, limit, False)
        assert both >= 143
        values = []
        for x in range(limit + 1):
            t = 128 * j - a - ceil(F(20 * h + 20 * (1024 * x + d) + 720, 44))
            if bits(j, h, a, d, x, True) >= 14:
                k = 0
            elif t >= 0:
                k = min(rows(b), 32768 // (16 * (t + 1)))
            else:
                k = rows(b)
            caps[b, x] = k
            values.append(k)
        assert values == sorted(values)
        print(b, limit, both, *values)
    return caps


def profiles(caps):
    incidence = [labels(b) for b in range(12)]
    vectors = {tuple(int(i in s) for s in incidence) for i in range(1024)}
    assert len(vectors) == 24
    points = {(0,) * 12}
    for cap in range(1, 6):
        points = {
            tuple(i + j for i, j in zip(p, v, strict=True))
            for p in points
            for v in vectors
        }
        if cap < 4:
            continue
        choices = {
            tuple(caps[b, min(i, LOCAL[b])] for b, i in enumerate(p)) for p in points
        }
        print(
            "cap, count vectors, split profiles, maximum splits",
            cap,
            len(points),
            len(choices),
            max(map(sum, choices)),
        )
        yield cap, choices


@cache
def reduction(i, w, p):
    return price_half(i, w, p) + earlier * F(2**120, 2**143)


def payment(cap, profiles):
    u, a, p = next(polynomials())
    assert (u, a) == (1, F(3, 5)) and min(p) >= 0
    blocks = (*range(12), 14, 15, 29)
    add = worst({i: width(i) for i in range(5)}, blocks)
    assert SUM + add == 779460356
    size = [100000 * s for s in (32, 15, 17, 16, 50)]
    maximum = reserve_by_class(profiles, size)
    k = SUM + add + maximum
    prior = sum(fees(F(SUM, k), p)[:5])
    weights = [F(width(i), k) for i in range(5)]
    unit = [extra(i, weights[i], p) for i in range(5)]
    base = F(k - SUM, k) * p[0] + worst(unit, blocks)
    rise = [
        max(0, reduction(i, weights[i] + F(size[i], k), tuple(p)) - unit[i])
        for i in range(5)
    ]
    half = reserve_by_class(profiles, rise)
    low = 72 * max(error(i, weights[i], 143, 14, p) for i in range(5))
    assert physical(14) == physical(15) == (3,) * 10 and physical(29) == (0,) * 10
    later = 10 * sum(
        error(i, weights[i], b, b, p) for i, b in [(3, 96), (3, 106), (0, 90)]
    )
    loss = earlier * (F(60, 2**160) + 10 * (F(1, 2**21) + F(1, 2**26) + F(1, 2**120)))
    charges = [prior, base, half, low, later, loss]
    total = ceil(PPB * sum(charges))
    joint = ceil(PPB * survival(F(1060207 + total, PPB)))
    print(
        "cap, allowance, six charges in ppb", cap, k, *(ceil(PPB * x) for x in charges)
    )
    print("image, combined, joint exhaustion ppb", total, 1060207 + total, joint)
    assert joint < 4000000


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for limit, placements in profiles(bounds()):
        payment(limit, placements)
