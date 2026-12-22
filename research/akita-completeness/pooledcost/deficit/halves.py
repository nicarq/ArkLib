from fractions import Fraction as F
from itertools import product
from math import ceil

from allowance import fees, norms
from expanded import extra, width, worst
from groups import CELLS, HALF, REF, SUM, moments, physical
from hinge import density, earlier, ev
from ledger import bits, groups, suffix
from schedule import LIMIT, PPB, polynomials
from separation import survival
from tariffs import mag


def labels(block):
    return {
        i
        for i in range(1024)
        if any(
            (64 * block) // 3 <= (16768 + 11 * i + l) % 256 <= (64 * block + 63) // 3
            for l in range(11)
        )
    }


def exceptions():
    rows = [labels(b) for b in range(12)]
    assert all(len(t) == 128 for t in rows)
    risk = {}
    print(
        "block, two-component exponent, one-component exponent, split counts at deficits 0 through 3"
    )
    costs = suffix()
    for b in range(12):
        j, h = groups(b)
        a, d = costs.get(b, (0, 0))
        both = bits(j, h, a, d, 3, False)
        one = bits(j, h, a, d, 3, True)
        assert both >= 151
        for delta in range(4):
            if bits(j, h, a, d, delta, True) >= 14:
                risk[b, delta] = 0
                continue
            t = 128 * j - a - ceil(F(20 * h + 20 * (1024 * delta + d) + 720, 44))
            if t < 0:
                risk[b, delta] = 10
                continue
            assert (
                44 * (128 * j - a - t) - 20 * h - 20 * (1024 * delta + d)
            ) * 7 >= 352 * 14
            risk[b, delta] = min(10, 32768 // (16 * (t + 1)))
        assert all(risk[b, i] <= risk[b, i + 1] for i in range(3))
        print(b, both, one, *[risk[b, s] for s in range(4)])
    patterns = {tuple(int(i in t) for t in rows) for i in range(1024)}
    assert len(patterns) == 24
    for count in (1, 2, 3):
        profiles = {
            tuple(risk[b, sum(t[b] for t in frame)] for b in range(12))
            for frame in product(patterns, repeat=count)
        }
        yield count, profiles


def reserve_by_class(profiles, value):
    def total(frame):
        return sum(
            sum(sorted((value[i] for i in physical(b)), reverse=True)[:k])
            for b, k in enumerate(frame)
        )

    return max(total(frame) for frame in profiles)


def half(i, w, p):
    coefficients = [F(z, 10**6) for z in HALF[i]]
    coefficients[0] -= F(REF[i], 10**6)
    n = w * ev(p, mag(coefficients) * F(20, 512 * CELLS[i]) / w)
    y = moments("half", (i,))
    m = w * sum(
        c * a * (20 / w) ** j for j, (c, a) in enumerate(zip(p, y, strict=True))
    )
    assert n <= 2**120 and m >= 0
    return earlier * (density * m + n * F(1, 2**151)) - w * p[0]


def error(i, w, b, e, p):
    g, linked, _, link, full = norms(i)
    normal = F(20, 512 * CELLS[i]) / w
    v = F(LIMIT, 512 * CELLS[i])
    n = w * ev(p, g * normal) + v * full
    l = (
        w
        * sum(c * m * normal**j for j, (c, m) in enumerate(zip(p, linked, strict=True)))
        + v * link
    )
    return earlier * (n / 2**b + 2 * l / 2**e)


def price(count, profiles):
    u, a, p = next(polynomials())
    assert u == 1 and a == F(3, 5) and min(p) >= 0
    blocks = (*range(12), 14, 15, 29)
    add = worst({i: width(i) for i in range(5)}, blocks)
    sizes = [100000 * s for s in (30, 14, 17, 16, 48)]
    reserve = reserve_by_class(profiles, sizes)
    k = SUM + add + reserve
    prior = fees(F(SUM, k), p)
    weights = [F(width(i), k) for i in range(5)]
    unit = [extra(i, weights[i], p) for i in range(5)]
    base = F(k - SUM, k) * p[0] + worst(unit, blocks)
    upgraded = [
        max(0, half(i, weights[i] + F(sizes[i], k), p) - unit[i]) for i in range(5)
    ]
    premium = reserve_by_class(profiles, upgraded)
    low = 72 * max(error(i, weights[i], 151, 14, p) for i in range(5))
    later = 10 * sum(
        error(i, weights[i], b, b, p)
        for i, b in [(3, 96), (3, 89 if count <= 2 else 87), (0, 90)]
    )
    loss = 10 * earlier * (F(2, 2**21) + F(1, 2**120) + F(1, 2**680)) + F(1, 2**160)
    terms = [sum(prior[:5]), base, premium, low, later, loss]
    print(
        "deficit, candidate profiles, maximum splits, allowance",
        count,
        len(profiles),
        max(map(sum, profiles)),
        k,
    )
    total = ceil(PPB * sum(terms))
    joint = ceil(PPB * survival(F(1060207 + total, PPB)))
    print(
        "old groups, new groups, half adjustment, response image error, later error, exclusions in ppb"
    )
    print(*(ceil(PPB * t) for t in terms))
    print(
        "image, response plus image, joint exhaustion ppb",
        total,
        total + 1060207,
        joint,
    )
    assert joint < 4000000


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for cap, choices in exceptions():
        price(cap, choices)
