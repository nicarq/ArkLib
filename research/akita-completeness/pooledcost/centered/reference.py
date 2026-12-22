from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import ceil, comb, isqrt

from multiplier import count_grid, inventory
from tariffs import (
    BLOCKS,
    J2,
    Q,
    abs_sum,
    coeff,
    coeffs,
    cost,
    d,
    density,
    dotpoly,
    ensemble,
    eps,
    eta,
    ev,
    h,
    mag,
    p,
    polypowers,
    quad,
    wts,
)

PPB = 10**9
earlier = F(1000421, 10**6)
whole_density = F(Q, Q - 99 * 1280)
retreat = 1 - F(1030124260072, 5 * 100 * 512 * 10**9)
prices, bands = inventory()
half, whole = count_grid()
exact, mass = ensemble(F(41, 10))


def convolve(a, b):
    return tuple(
        sum(comb(i, j) * a[j] * b[i - j] for j in range(i + 1)) for i in range(9)
    )


@cache
def one(kind, i):
    grid = whole if kind != "half" else half
    n = sum(grid)
    den = 1000 * 400**4 if kind == "res" else 1
    step = 2 if kind == "half" else 1
    values = [
        sum(v * (j - 4816) ** k * 400 ** (4 - k) for k, v in enumerate(coeffs[i]))
        if kind == "res"
        else prices[i][step * j]
        for j in range(len(grid))
    ]
    avg = ceil(F(sum(v * x for x, v in zip(grid, values)), den * n))
    terms = [(v - avg * den, x) for x, v in zip(grid, values) if x]
    moments = tuple(
        ceil(abs(F(sum(x * v**k for v, x in terms), n * den**k))) for k in range(9)
    )
    for _ in range(3):
        moments = convolve(moments, moments)
    return moments


@cache
def group(kind, placement):
    out = (1,) + (0,) * 8
    for i in placement:
        out = convolve(out, one(kind, i))
    return out


def count(b):
    if b in BLOCKS:
        return 3 if b in (0, 3) else 2
    if b in (12, 13, *range(16, 23)):
        return 10
    return 4 if 23 <= b <= 28 else 0


def lanes(b):
    return tuple(bands[(3312 + 80 * b + 8 * j) % 512] for j in range(10))


def profile():
    slots = {}
    for b in range(30):
        n = count(b)
        v = lanes(b)
        rm = 10 - n - int(b in BLOCKS)
        if n:
            slots[b, "whole", 0] = {tuple(sorted(x)) for x in combinations(v, n)}
        if b in BLOCKS:
            slots[b, "half", 0] = {(x,) for x in v}
        sets = {tuple(sorted(x)) for x in combinations(v, rm)}
        for k in range(rm):
            slots[b, "res", k] = {(u[k],) for u in sets}
    sz = {
        key: 1 + isqrt(max(group(key[1], x)[2] for x in choices))
        for key, choices in slots.items()
    }
    den = sum(sz.values())
    weights = {k: F(v, den) for k, v in sz.items()}
    assert den == 46095619198 and len(sz) == 191
    assert {(weights[k], i) for k in slots if k[1] == "res" for (i,) in slots[k]} == {
        (w, i) for w, v in wts for i in v
    }
    return slots, weights


@cache
def bill(kind, w, placement):
    if kind != "res":
        z = group(kind, placement)
        s = h / w
        return w * whole_density * (
            p + cost * (s * z[1] + F(4, 3) * s * s * z[2]) + F(5, 2) * s**8 * z[8]
        ), F(0)
    (i,) = placement
    a, b, k = coeff(i)
    ya = list(polypowers(a, 2))
    yb = list(polypowers(b, 6))
    s = h / (1000 * w)
    ref = p + cost * (
        s * dotpoly(exact, ya[1]) + F(4, 3) * s * s * dotpoly(exact, ya[2])
    )
    ref += F(9, 5) * sum(
        v * s**j * dotpoly(exact, z) for j, (v, z) in enumerate(zip(quad, yb))
    )
    ref += 7 * 8 * k * s * sum(v * exact[(j,) if j else ()] for j, v in enumerate(J2))
    paired = cost * (
        s * dotpoly(mass, ya[1], True) + F(4, 3) * s * s * dotpoly(mass, ya[2], True)
    )
    paired += F(9, 5) * sum(
        abs(v) * s**j * dotpoly(mass, z, True) for j, (v, z) in enumerate(zip(quad, yb))
    )
    paired += 7 * 8 * k * s * abs_sum(J2, mass)
    value, inner = s * mag(a), s * mag(b)
    full = (
        p
        + cost * (value + F(4, 3) * value**2)
        + F(9, 5) * ev(tuple(map(abs, quad)), inner)
        + 7 * k * s * mag(J2)
    )
    assert full < 2**75
    return w * density * ref, w * (2 * eta * paired + eps * full)


def report():
    slots, w = profile()
    ordinary = {
        k: max(bill(k[1], w[k], x)[0] for x in choices) for k, choices in slots.items()
    }
    old140 = d * sum(v for k, v in ordinary.items() if k[1] != "res")
    old176 = old140 + d * sum(
        v for k, v in ordinary.items() if k[1] == "res" and k[0] in range(23, 29)
    )
    old160 = d * sum(v for k, v in ordinary.items() if k[1] == "res")
    assert [ceil(x * PPB) for x in (old140, old176, old160)] == [
        1139068,
        1736086,
        2760552,
    ]
    errors = F(139788128, 10**15) + sum(F(1, 2**i) for i in (76, 159, 91))
    base = retreat**4096 + errors
    assert ceil(PPB * (base + old140 + old160)) == 3899826
    print(
        "original references ppb",
        *(ceil(x * PPB) for x in (old140, old176, old160)),
        3899826,
    )
    remaining = 0
    total = base
    simple = base
    for key, v in ordinary.items():
        b, kind, k = key
        if b in BLOCKS:
            continue
        if kind == "res" and b in (6, 7, 8, 9, 14):
            total += d * v
            simple += d * v
            remaining += 1
        else:
            total += earlier * v
            simple += earlier * v
    margins = []
    for b in BLOCKS:
        n = count(b)
        r = 10 - n - 1
        remaining += 4
        v = lanes(b)
        choices = set()
        for common in combinations(range(10), n):
            whole = tuple(sorted(v[j] for j in common))
            for j in range(10):
                if j in common:
                    continue
                other = tuple(
                    sorted(v[k] for k in range(10) if k not in common and k != j)
                )
                choices.add((whole, (v[j],), other))
        costs = []
        savings = []
        nominal = d * sum(x for k, x in ordinary.items() if k[0] == b and k[1] == "res")
        fixed = earlier * sum(
            x for k, x in ordinary.items() if k[0] == b and k[1] != "res"
        )
        for full, split, other in choices:
            gross = earlier * sum(
                bill(kind, w[b, kind, 0], u)[0]
                for kind, u in [("whole", full), ("half", split)]
            )
            assert len(other) == r
            room = []
            for j, i in enumerate(other):
                key = b, "res", j
                standard, fee = bill("res", w[key], (i,))
                assert earlier * (standard + fee) <= d * standard
                delta = d * ordinary[key] - earlier * (standard + fee)
                margins.append(delta)
                room.append(delta)
            saving = sum(sorted(room)[: r - 4])
            costs.append(gross + nominal - saving)
            savings.append(saving)
        total += max(costs)
        simple += fixed + nominal - min(savings)
        print(
            "block",
            b,
            "allowed profiles",
            len(choices),
            "minimum saving trillionths",
            int(min(savings) * 10**12),
        )
    assert remaining == 82
    print("smallest per placement spare trillionths", int(min(margins) * 10**12))
    print("without coupling old designations ppb", ceil(PPB * simple))
    print(
        "joint designation ppb",
        ceil(PPB * total),
        "remaining",
        4000000 - ceil(PPB * total),
    )
    assert (
        total <= simple
        and ceil(PPB * simple) == 3893341
        and min(margins) > F(1980, 10**12)
    )
    gain = F(200, 199) * 512 * PPB * h * F(5, 3)
    assert 5 * gain * earlier == F(320134720000000, 25624340969291)
    for excess in (0, 25000, 50000, 75000):
        quote = F(3893341 + excess, PPB)
        k = 1 + (quote - p) / cost
        limits = []
        for shift in (0, 10000, 20000, 30000, 35000, 40000):
            r = ((106659 - excess) / gain - k * shift) // (5 * earlier)
            if r >= 0:
                assert (
                    3893341 + excess + gain * (shift * k + 5 * earlier * r) <= 4000000
                )
                limits.append((shift, r))
        print("sufficient raw (shift, tail) ppb at image excess ppb", excess, limits)
    return simple


if __name__ == "__main__":
    report()
