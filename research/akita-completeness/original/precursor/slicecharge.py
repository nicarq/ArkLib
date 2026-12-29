from itertools import pairwise
from math import ceil, isqrt

import angles4
import bias
import cellshape
import columns5
from law import F, Q, p, rr, sqrt_up

assert __debug__
UNIT = 10**38
CAP = 224 * 1024
BREAKS = (*range(90000, CAP, 1000), CAP)
ROOTS = 32 * 2**16
CUTOFF = 1 << 19
VARIANCE = [94000, 95500, 78100, 100000, 94000, 92500, 94500]
MODELS = ((0, 1, 2, 6), (3, 4), (3, 5))


def charges():
    assert 4096 * rr ** (300 * 128) < 4100
    L = 2**129
    bad = 4100 * 2**16 * (F(2, L**2) + F(2, 16 ** (128 - 3 * 32)))
    clean = 4100 * F(2, 16 ** (4 * (64 - 32)))
    assert clean < bad < F(1, 2**97)
    assert 3 * 32 < 128
    regular = (
        F(2, Q * p**2)
        + F(10**6 + 6 * ROOTS, Q**2)
        + F(7, Q * 2**140)
        + F(1, 2**226)
        + bad / Q
    )
    assert regular < F(1, 2**190)
    assert 1 + 32 * 16 * 25**2 < CUTOFF
    assert 2 * (24 - 11) > 24 and 2 * (32 - 11) > 32
    face = 4100 * (F(2, L**4) + F(2, 16 ** (2 * (64 - 32))))
    assert face < F(1, 2**200)
    assert 16 * 4 == 64
    assert 12 * 4 == 48
    assert 4 * F(2, 2**200) + F(4 * 16, Q) < F(1, 2**120)
    assert angles4.alias(F(13, 10), F(3, 10), 150, True) + 2 < 1552


def variance(i, u, raw, v):
    hist = [(x - 16 * u, h) for x, h in raw]
    assert sum(h for _, h in hist) == p
    assert sum((15 * abs(x) + 16) ** 2 * h for x, h in hist) < (240**2) * p * v
    d = F(abs(sum(x * h for x, h in hist)), 16 * p) + F(1, 15)
    assert d < (2 if i == 2 else 5)
    return v, d


def multiplicities(A, m, v, d, reduced, native=False):
    h = F(isqrt(v // 2) + 1, A)
    assert 2 * (h * A) ** 2 >= v
    zero = d / A
    t = [1, zero] + [F(v, A * A)] * (m - 1)
    y = bias.power(t, 8)
    c = [z / F(8) ** k for k, z in enumerate(y)]
    line = F(1, 8) + zero
    b = max(line, h / 4)
    cap = max(zero, h / 8)
    price = [UNIT]
    for k in range(1, m + 1):
        a = c[k] if k % 2 == 0 else sqrt_up(c[k - 1] * c[k + 1])
        cap = min(cap, a)
        if k == 2:
            b = min(b, line**2 + F(v, 4 * A * A))
        if native:
            price.append(ceil(UNIT * max(sqrt_up(cap), b)))
            continue
        w = max(sqrt_up(cap), b, F(1, 25))
        factor = sqrt_up(sqrt_up(w**5)) if reduced else sqrt_up(w**3)
        price.append(ceil(UNIT * factor))
    assert all(UNIT >= x >= y for x, y in pairwise(price))
    if native:
        return columns5.slice_moments(price, UNIT)
    z = bias.conv(
        bias.power(price, 4), bias.power([f * 2**k for k, f in enumerate(price)], 12)
    )
    return [min(1, F(CUTOFF * a, UNIT**16 * 28**k)) for k, a in enumerate(z)]


def regular(i, reduced, *, clipped=False, native=False):
    if clipped:
        from raised import envelope, hist

        assert i == 0 and reduced
        raw = hist(12, F(2, 5))
        u, A, m = 327, 1024, 24
        v, d = variance(i, u, raw, 58300)
        assert envelope(12, F(2, 5)) + d < A
    else:
        u, A, m = (166, 1552, 31) if i == 2 else cellshape.STATES[i]
        raw = cellshape.histogram(i)
        v, d = variance(i, u, raw, VARIANCE[i])
    h = multiplicities(A, 2 * m, v, d, reduced, native)
    costs = []
    for d, y, iid in cellshape.squares(i, u, m, raw):
        b = cellshape.multiply(y, y)
        a = [abs(t) * F(A * 224, 6240) ** k for k, t in enumerate(b)]
        first = sum(a) * columns5.AVERAGE if native else F(sum(a), 2**190)
        second = sum(x * z for x, z in zip(a, h)) / Q
        costs.append(
            (y, [(iid + ceil(z)) * 6240 ** (2 * d) for z in (first, first + second)])
        )
    out = {}
    for x in BREAKS[:-1]:
        z = x - 224 * 144 if clipped else cellshape.cross(i, x)
        vals = [F(1)] * 2
        for y, nums in costs:
            if not cellshape.positive(z, u, y):
                break
            den = cellshape.eval_at(z, u, y) ** 2
            vals = [min(a, F(b, den)) for a, b in zip(vals, nums)]
        out[x] = vals
    return out


def tails(reduced=False, *, separate=False, native=False):
    by = [regular(i, reduced, native=native) for i in range(len(VARIANCE))]
    eligible = MODELS
    if reduced:
        eligible = (MODELS[0] + (len(by),), *MODELS[1:])
        by.append(regular(0, True, clipped=True, native=native))
    return {
        x: min(
            1,
            sum(
                n * min(by[i][x][j] for i in models)
                for j, n in enumerate((0, 4) if separate else (3, 1))
                for models in eligible
            ),
        )
        for x in BREAKS[:-1]
    }


def outside(n, *, double=False):
    l = 0 if double else min(n, 32)
    w = 2 * n - l
    terms = [
        F(sum((2 * t * t - 683) ** k for t in range(-32, 32)), 64 * 2**k)
        for k in range(21)
    ]
    m = bias.conv(
        bias.power(terms, l), bias.power([t * 2**k for k, t in enumerate(terms)], n - l)
    )
    a = [rr**n * m[k] + F(8 * (12000 * w) ** k, Q) for k in range(0, 21, 2)]

    def prob(x):
        t = x - (224 - w) * 1024 - F(683 * w, 2)
        if t <= 0:
            return F(1)
        return min([F(1)] + [a[j] / t ** (2 * j) for j in range(1, len(a))])

    return prob
