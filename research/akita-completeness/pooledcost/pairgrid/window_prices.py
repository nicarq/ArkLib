from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import ceil, floor

from gridtail import quote
from groups import CELLS, QUAD, REF, TARIFF, physical
from hinge import density, earlier, exact, mass, whole_density
from rowbounds import Q, upper_root
from tariffs import dotpoly, mag, polypowers, spec
from weighted_tail import TARGET, limit
from window_rank import CAPS, OBSERVATIONS, PROFILES, effective, linked, loss, regular

SHARE = F(3982, 10**6)
SLOTS = (0, 1, 2, 3, 4, 5, 10, 11)
WIDTH = (101000, 47000, 70000, 68000)
MINIMUM = (0,) + tuple(p + 1 for p in CAPS[:-1])
SCALE = 10**9


def four():
    limit_4 = Q**512 * 16**2048 + 81 * Q**256 * 256**2048
    assert F(limit_4**2, Q**2048) < F(1, 2**16000)
    assert F(1, 2**257) + F(1, 2**16000) < F(1, 2**256)
    total = 0
    print("block, complete label, largest four-image contribution in billionths")
    for b in SLOTS:
        good = []
        for i in range(1024):
            r, j = divmod(16768 + 11 * i, 256)
            if (
                r < 109
                and j + 10 < 256
                and 64 * b <= 3 * j
                and 3 * (j + 10) + 1 < 64 * (b + 1)
            ):
                good.append(i)
        assert good
        cost = 0
        for p in {tuple(sorted(c)) for c in combinations(physical(b), 4)}:
            t, f = quote("whole", p, SHARE)
            cost = max(cost, t + earlier * whole_density * f / SHARE)
        print(b, good[0], ceil(SCALE * cost))
        total += cost
    bound = max(max(row) for row in TARIFF)
    assert earlier * 8 * bound / 2**128 < SHARE / SCALE
    return total + F(1, SCALE)


@cache
def polynomial(i):
    a = QUAD[i][0] // 100 + 1
    b = QUAD[i][1] // 100
    c = WIDTH[i]
    assert a >= 1000 * TARIFF[i][4816]
    scale = 400**4
    d = max(
        0,
        max(
            ceil(F(scale * ((1000 * z - a) * 400**2 - b * t * 400 - c * t * t), t**6))
            for t, z in enumerate(TARIFF[i], start=-4816)
            if t
        ),
    )
    assert all(
        scale * ((1000 * z - a) * 400**2 - b * t * 400 - c * t * t) <= d * t**6
        for t, z in enumerate(TARIFF[i], start=-4816)
    )
    den = 1000 * 512 * CELLS[i]
    return F(a - REF[i], den), F(b, den), F(c, den), F(d, den)


@cache
def test(i, origin, power):
    a, b, c, _ = polynomial(i)
    terms = (a - origin / 8, b, c)
    shape = list(polypowers(terms, power))[-1]
    ordinary = dotpoly(exact, shape)
    linked_mass = dotpoly(mass, shape, True)
    norm = mag(terms) ** power
    assert ordinary > 0
    return ordinary, norm, linked_mass


@cache
def correction(i):
    d = polynomial(i)[-1]
    return 8 * d * exact[(6,)], d * sum(t**6 for t in spec), 8 * d * mass[(6,)]


def charges(cap, moments):
    a1, b1 = loss(regular(cap), cap, 1)[-2:]
    p = effective(cap)
    a2, b2 = loss(linked(p), p, 2)[-2:]
    grid, full, pairs = moments
    return (density * grid + a1 * full + 2 * a2 * pairs,) + tuple(
        b1 * full * (kind == regular(cap)) + 2 * b2 * pairs * (kind == linked(p))
        for kind in PROFILES
    )


def option(i, cap, power, origin):
    mu = charges(cap, test(i, origin, power))
    h = upper_root(earlier * sum(mu) / SHARE, power, 1000)
    assert h > 0
    slope = power * h ** (power - 1)
    vector = (origin + (power - 1) * h / power,) + tuple(
        earlier * (z / slope + x) / SHARE
        for z, x in zip(mu, charges(cap, correction(i)), strict=True)
    )
    assert min(vector) >= 0
    return tuple(ceil(v * SCALE) for v in vector)


@cache
def choice(i, cap):
    return min(
        (option(i, cap, p, F(o, 1000)) for o in (0, 50, 100, 150) for p in (2, 4)),
        key=sum,
    )


def maximum(b, index):
    room = 2048 + OBSERVATIONS[b]
    assert room <= CAPS[-1]
    table = {0: 0}
    for i in physical(b):
        nxt = {}
        for x, prior in table.items():
            for lower, cap in zip(MINIMUM, CAPS, strict=True):
                y = x + lower
                if y > room:
                    break
                nxt[y] = max(nxt.get(y, 0), prior + choice(i, cap)[index])
        table = nxt
    return max(table.values())


def main():
    assert TARGET > SHARE
    whole = four()
    print("class, quadratic and correction coefficients")
    for i in range(4):
        print(i, *polynomial(i))
    print(
        "block, threshold, ordinary charge and one spectral charge per interval in trillionths"
    )
    extra = 0
    for b in OBSERVATIONS:
        values = [maximum(b, k) for k in range(2 + len(PROFILES))]
        print(b, *values)
        extra += sum(values)
    budget = F(ceil(whole * SCALE) + ceil(F(extra, 1000)), SCALE)
    print(
        "upper bounds for 32, 40 and 72 images in billionths",
        ceil(whole * SCALE),
        ceil(F(extra, 1000)),
        ceil(budget * SCALE),
    )
    tau = F(157045, 10**6) + budget
    limit0, i, k, t = limit(F(919375, SCALE), tau)
    assert budget <= F(104539693, SCALE) and limit0 >= F(192600, 10**6)
    print(
        "remaining thirty-image cap, line and scales, sufficient excess over .100 and .150 in billionths"
    )
    for s in (F(1, 10), F(3, 20)):
        print(floor(limit0 * 10**6), i, k, t, floor((limit0 - s) * SHARE * SCALE))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
