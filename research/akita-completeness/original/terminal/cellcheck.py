from math import log, log2

import angles4
from cellshape import F, ceil, comb, grid, law
from cert4 import rank
from light4 import truegrid
from tail3 import bigexp, q

from terminal import Q, cache, density, explow, factorial, mul

assert __debug__


def estimate():
    assert 40 * density ** (128 * 306) < 41
    assert 7 * F(1, q - 2) < F(8, q)

    a = F(1, 16**4)
    poor = 41 * ((5 * a) ** 16 + 4 * (a**7 + a**6))
    assert F(3 * q**4, q - 1) < (F(3, 2) * 2**96) ** 4
    trig = F(3 * 2**95, q**2) + F(40 + 12, q**2) + F(8, q) * (poor + F(13, q - 2))
    print("character bits", -log2(trig))
    assert trig < F(1, 2**159)
    B = F(1, 2**7)
    err = (
        law.rec((1,) * 64, 1, 7) * F(q - 1, q - 2) ** 7
        + F(21, q) * (F(128, q - 2) / (B - a) + F(32, q - 2) + 2 * a**96)
        + F(1, 2**381)
    )
    assert err < F(1, 2**235)


def exclusions():
    common = F(4 * comb(8, 2) + 64 * 2 * 14 * 2, q**2)
    rankbad = rank() / 100 + common + 41 * 4 * 2 * F(1, 16 ** (4 * 96))
    opening = F(4 * comb(8, 2), q**2) + 4 * 64 * (F(1, 2**170) + F(16, q * 2**38))
    print("common log cost", -log(rankbad + opening))
    assert (rankbad + opening) * bigexp(104) < Q


@cache
def one(t, upper):
    return (
        sum(
            (F(bigexp(t * x * x), Q) if upper else F(explow(t * x * x), Q)) if x else 1
            for x in range(-32, 32)
        )
        / 64
    )


def base(t):
    return one(t, False) ** 32 * one(2 * t, False) ** 96


def ancillary(t):
    for w in [1, 2]:
        y = one(2 * w * t, True) / one(w * t, False) ** 2
        assert (density * y) ** 8 < 3**2

    d = F(1, 2**170) + F(16, q * 2**38)
    gain = 1 + F(96) * law.sqrt_up(d) * F(bigexp(12), Q)
    assert density ** (128 * 103) * gain * bigexp(F("0.00001")) < explow(F("0.00033"))


def fallback(t):
    u = t * 28

    individual = density**8 * one(u, True) ** 8
    y = F(bigexp(1024 * u), Q)

    price = F(48, q) * (individual + F(8, q) * (400 * y) ** 8)
    return price


def small(t, c, d):
    m = truegrid(d)
    theta = t * 6240
    r = F(c - 224 * F(683, 2), 6240)
    vals = [theta**j / factorial(j) for j in range(d)]
    vals.append(F(bigexp(theta * r), Q) / r**d)
    iid = sum(x * y for x, y in zip(m, vals))
    fee = F(1, 2**159) * sum(y * F(224 * 12000, 6240) ** i for i, y in enumerate(vals))
    return (density**128 * iid + fee) * F(bigexp(t * 224 * F(683, 2)), Q)


def premium(t, c, d):
    main = small(t, c, d)
    rare = fallback(t)
    b = base(t)
    print("small tilt", float(t), "cost", log(main / b), "fallback log", log(rare / b))
    return main + rare, b


def integrals():
    xs = range(115000, 229376, 200)
    grids = [grid(i, xs.start, xs.step) for i in range(7)]
    bounds = [
        [min(grids[i][k][0] for i in group) for k in range(len(xs))]
        for group in [(0, 1, 2, 6), (3, 4), (3, 5)]
    ]
    for s in [30] + list(range(50, 801, 50)):
        c, d, allow = (
            (229376, 22, ".000004")
            if s <= 200
            else (130000, 22, ".006")
            if s <= 400
            else (115000, 20, "3.07")
        )
        t = F(s, 10**6)
        ancillary(t)
        a, b = premium(t, c, d)
        fees = [0, 0, 0]
        peak = 1
        if c < 229376:
            unit = bigexp(t * xs.step)
            val = bigexp(t * c)
            for m, x in enumerate(xs):
                if x < c:
                    continue
                nxt = mul(val, unit)
                for idx, y in enumerate(bounds):
                    fees[idx] += ceil((nxt - val) * y[m])
                    if s == 800 and 120000 <= x <= 206000:
                        peak = max(peak, F(ceil(nxt * y[m]), Q))
                val = nxt
            print(
                "MGF and peak", s, [log((a + F(f, Q)) / b) for f in fees], log(peak / b)
            )
        if s == 800:
            cdf(xs, bounds)
            assert (
                peak + fallback(t) + F(bigexp(t * 206000), explow(F(104)))
            ) * Q < b * explow(F("0.5"))
        assert (a + F(max(fees), Q)) * Q < b * explow(F(allow))


def cdf(xs, bounds):
    unit = F(8, 10**4)
    b = F(int(base(unit) * Q), Q)
    pay = F(Q, explow(F(104)))
    t = 2 * unit
    aux = F(ceil(density**128 * one(t, True) ** 32 * one(2 * t, True) ** 96 * Q), Q)
    eps = F(1, 2**170) + F(16, q * 2**38)
    rare = F(3, 10**4)
    atom = F(ceil(fallback(rare) * Q), Q)
    den = F(ceil(density ** (128 * 102) * Q), Q)
    from collections import defaultdict

    tops = defaultdict(F)
    for m, x in enumerate(xs):
        if x < 120000 or x >= 210000:
            continue
        v = max(y[m] for y in bounds) + atom * F(Q, explow(rare * x))
        u = aux * F(Q, explow(t * x))
        other = den * (u + 8 * law.sqrt_up(eps * u))
        if x < 130000:
            v = max(y[m] for y in bounds) + fallback(unit) * F(Q, explow(unit * x))
            mm = F(ceil(one(unit, True) ** 32 * one(2 * unit, True) ** 96 * Q), Q)
            other = mm * F(bigexp(F(".00033")), explow(unit * x))
        loss = (max(v, other) + pay) * F(bigexp(unit * (x + xs.step)), Q) / b
        key = x // 5000 * 5000
        tops[key] = max(tops[key], loss)
    table = [
        "-.68",
        "-.64",
        "-1.27",
        "-4.10",
        "-5.58",
        "-5.46",
        "-5.47",
        "-5.06",
        "-4.36",
        "-3.43",
        "-2.30",
        "-1.10",
        "-1.46",
        "-4.58",
        "-6.78",
        "-6.01",
    ]
    assert max(tops[120000], tops[125000]) * Q < explow(F(".50"))
    for k, z in enumerate(table):
        assert tops[130000 + k * 5000] * bigexp(-F(z)) < Q
    print("CDF", [(k, round(log(v), 4)) for k, v in tops.items() if k >= 130000])


if __name__ == "__main__":
    integrals()
    estimate()
    exclusions()
    angles4.run()
