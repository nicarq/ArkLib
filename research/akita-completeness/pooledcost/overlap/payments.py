from fractions import Fraction as F
from functools import cache
from itertools import combinations_with_replacement, pairwise
from math import ceil

from allowance import fees
from capacities import margin
from choices import DELTA, EXCEPTION, RETRY, B
from coefficients import CAP, PALETTE, polygon
from edge_shift import strengthened
from expanded import extra, rows, width, worst
from groups import CELLS, HALF, REF, SUM, TARIFF, moments, physical
from halves import error, labels, reserve_by_class
from hinge import density, earlier, ev
from offers import LIMIT, PRICE, UNIT, hull
from partners import supplements, verify_companions
from schedule import PPB, hinges, interval
from subset import target
from tariff import scaled
from tariffs import mag
from widths import INCREMENTS, quadratic

TERMS = {
    0: (795, 655, 600, (116243088259, 104826120066, 20953746057, 228456397)),
    6: (755, 850, 690, (227826436504, 179882738160, 29179619995, 253903033)),
    9: (755, 850, 734, (417028111649, 238073862807, 24324207164, 356509409)),
}


@cache
def omitted(i):
    assert 0 <= i < 4
    a, b, up = polygon(i, hull(i, TARIFF[i]))
    m = CELLS[i]
    n = m - 1
    end = len(a) - 1
    assert end == n * LIMIT + CAP
    y = F(a[end], b[end] * PRICE)
    slope = F(up[-1], b[end] * b[end - 1] * PRICE)

    def curve(t):
        return F(a[t], b[t] * PRICE) if t <= end else y + (t - end) * slope

    h = max(
        curve(LIMIT + n * e) - F(3 * n * z, m * UNIT) for e, z in enumerate(TARIFF[i])
    )
    assert h >= 0 and len(TARIFF[i]) == LIMIT + 1
    delta = (h + F(3 * n - m, m) * F(REF[i], 10**6)) / 64
    print(
        "omitted class, intercept and increment ppb",
        i,
        ceil(h * PPB),
        ceil(delta * PPB),
    )
    return delta


@cache
def envelopes(case):
    alpha, l, c, (p0, p1, p2, p6) = TERMS[case]
    assert (alpha, l) in PALETTE
    a = F(alpha, 1000)
    center = F(c, 1000)
    base = B
    if case:
        verify_companions(case)
        base += sum(sorted(map(omitted, physical(case)), reverse=True)[:2])
    assert base <= center
    p = tuple(F(z, 10**15) for z in (p0, p1, p2, 0, 0, 0, p6))
    assert min(p) >= 0 and p[6] > 0
    lines = [(a * s / 20, t + s * a * center) for s, t in hinges()]
    assert all(interval(p, s, t) >= 0 for s, t in lines)
    radius = 19
    q = (p[0], p[1], p[2], F(0), radius**2 * p[6])

    def derivative(x):
        return q[1] + 2 * x * q[2] + 4 * x**3 * q[4]

    assert all(derivative(-radius) <= s <= derivative(radius) for s, _ in lines)
    print(
        "case, center millionths, upper millionths, quartic coefficient",
        case,
        ceil(base * 10**6),
        c * 1000,
        q[4],
    )
    return F(l, 1000), p, q


@cache
def limits():
    result = []
    sets = [labels(k) for k in range(12)]
    hist = {tuple(k for k, s in enumerate(sets) if j in s) for j in range(1024)}
    pairs = {tuple(sorted([k, (k + 1) % 12])) for k in range(12)}
    assert hist == pairs | {(j,) for j in range(12)}
    for b in range(12):
        splits = []
        discounts = []
        for delta in range(11):
            bits = [target(b, delta, i) for i in range(1, 11)]
            ordinary = [
                max(t(b, delta, True, 14, i)[0] for t in (margin, strengthened)) > 0
                for i in range(1, 11)
            ]
            splits.append(
                min(
                    rows(b),
                    sum(
                        z < 143 or not good
                        for z, good in zip(bits, ordinary, strict=True)
                    ),
                )
            )
            discounts.append(tuple(z for z in bits if z < 143))
        assert splits == sorted(splits)
        for x, y in pairwise(discounts):
            assert len(y) >= len(x) and all(t <= s for s, t in zip(x, y))
        assert splits[0] == 0 and not discounts[0]
        result.append(tuple(zip(splits, discounts, strict=True)))
        print("split bound", b, *splits)
    return result


@cache
def configurations(cap, case):
    assert (cap, case) in ((9, 0), (10, 0), (10, 6), (10, 9))
    ls = limits()
    active = range(12) if not case else (case - 1, case)
    frames = set()
    for edges in combinations_with_replacement(active, cap):
        t = [0] * 12
        for j in edges:
            t[j] += 1
            t[(j + 1) % 12] += 1
        if not case:
            for j in (6, 9):
                t[j] = min(9, t[j])
        else:
            assert t[case] == 10
            assert all(t[j] == 0 for j in (0, 2, 3))
        frames.add(tuple(x[d] for x, d in zip(ls, t, strict=True)))
    profiles = {tuple(x for x, _ in f) for f in frames}
    exceptions = {
        tuple((b, z) for b, (_, bits) in enumerate(f) for z in bits if z)
        for f in frames
    }
    for f in frames:
        assert [b for b, (_, bits) in enumerate(f) for z in bits if not z] == (
            [case, case] if case else []
        )
    print(
        "cap, case, profiles, maximum split count",
        cap,
        case,
        len(profiles),
        max(map(sum, profiles)),
    )
    print("exception profiles", *sorted(exceptions))
    return profiles, exceptions


def reserve(exceptions, charge):
    return max(sum(charge(b, z) for b, z in frame) for frame in exceptions)


@cache
def split_price(i, w, bits, p):
    if bits == 143:
        coeffs = [F(z, 10**6) for z in HALF[i]]
        coeffs[0] -= F(REF[i], 10**6)
        norm = mag(coeffs)
        y = moments("half", (i,))
    else:
        y, norm = quadratic(i)
    spectral = w * ev(p, norm * F(20, 512 * CELLS[i]) / w)
    mean = w * sum(
        c * m * (20 / w) ** j
        for j, (c, m) in enumerate(zip(p, y[: len(p)], strict=True))
    )
    assert w > 0 and mean >= 0 and spectral >= 0
    return earlier * (density * mean + spectral * F(1, 2**bits)) - w * p[0]


def payment(cap, case, wide, narrow, premium, v):
    ell, p, q = envelopes(case)
    assert 0 < premium <= narrow <= wide and bool(case) == bool(v)
    profiles, exceptions = configurations(cap, case)

    def boost(b, z):
        assert z >= 50 and 0 <= b < 12
        return premium if z >= 85 else wide if z < 64 else narrow

    blocks = (*range(12), 14, 15, 29)
    assert SUM + worst({i: width(i) for i in range(5)}, blocks) == 779460356
    k = (
        779460356
        + reserve_by_class(profiles, INCREMENTS)
        + reserve(exceptions, boost)
        + 16 * v
    )
    prior = sum(fees(F(SUM, k), p)[:5])
    weights = [F(width(i), k) for i in range(5)]
    unit = [extra(i, weights[i], p) for i in range(5)]
    assert min(unit) >= 0
    base = F(k - SUM, k) * p[0] + worst(unit, blocks)
    split = [weights[i] + F(INCREMENTS[i], k) for i in range(5)]
    rise = [max(0, split_price(i, split[i], 143, p) - unit[i]) for i in range(5)]
    ordinary = reserve_by_class(profiles, rise)

    def increment(b, z):
        def price(i):
            w = split[i] + F(boost(b, z), k)
            return split_price(i, w, z, p if z >= 85 else q)

        return max(0, *(price(i) - unit[i] - rise[i] for i in set(physical(b))))

    upgrade = reserve(exceptions, increment)
    assert physical(14) == physical(15) == (3,) * 10 and physical(29) == (0,) * 10
    early = 72 * max(error(i, weights[i], 143, 14, p) for i in range(5))
    late = 10 * sum(
        error(i, weights[i], b, b, p) for i, b in [(3, 96), (3, 107), (0, 95)]
    )
    loss = earlier * (
        F(50, 2**160) + 10 * (F(1, 2**40) + F(1, 2**34) + F(1, 2**41) + F(1, 2**120))
    )
    companions = sum(supplements(case, 2, F(v, k), p)) if case else 0
    charges = [prior, base, ordinary, upgrade, early, late, loss, companions]
    total = ceil(PPB * sum(charges))
    x = scaled(ell)
    joint = ceil(PPB * (EXCEPTION + RETRY * (DELTA + F(x + total, PPB))))
    print(
        "costs in ppb",
        cap,
        case,
        k,
        *(ceil(PPB * z) for z in charges),
        total,
        x,
        joint,
        flush=True,
    )
    return joint


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for cap, case, wide, narrow, premium, v, bound in (
        (9, 0, 30, 19, 11, 0, 958510),
        (10, 0, 57, 19, 8, 0, 1142430),
        (10, 6, 35, 19, 10, 3, 1473307),
        (10, 9, 62, 16, 10, 5, 2256782),
    ):
        assert (
            payment(cap, case, wide * 10**6, narrow * 10**6, premium * 10**6, v * 10**6)
            <= bound
        )
