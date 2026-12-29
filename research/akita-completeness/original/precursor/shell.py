"""One-column range factors retaining the known rows on the inner mask shell."""

from fractions import Fraction as F
from functools import cache
from itertools import pairwise
from math import ceil, comb, isqrt

from column import P, alpha, cos_range, exp_up, moment, pair, root_up, sing, up

assert __debug__
M = 1024
S = 10**14
N = 10**9
CELL = 229376
STEP = 32
BLOCK = 64**2


@cache
def parameters(loss):
    r = 1 - F(loss, 10**6)
    a = F(ceil(S * ((r**64 + r**-64) / 2 - 1) / (4096 * 128)), S)
    b = F(int(S * F(31, 128) * (1 - r + (1 - r) ** 2 / 2) ** 2), S)
    return r, a, b


def endpoint(a, k):
    x = 1 + a * 128 * BLOCK
    v = sum(comb(k, j) * comb(128 - k, 31 - j) * x**j for j in range(min(31, k) + 1))
    return ceil(P * v / comb(128, 31))


def complement(b, e):
    term = z = P
    for j in range(1, 10):
        term = term * b.numerator * e // (b.denominator * 2 * j * (2 * j - 1))
        z += term
    return z * (alpha.denominator - alpha.numerator) // alpha.denominator


@cache
def cells(loss):
    r, a, b = parameters(loss)
    assert 0 < loss <= 21000 and 64 * (1 - r) / r < F(7, 5)
    assert 3 * 30 < 97
    cap = F(7, 5)
    assert exp_up(2 * cap) < 4 * P * (cap**3 + cap)
    ends = [endpoint(a, k) for k in range(CELL // BLOCK + 1)]
    assert all(x < y for x, y in pairwise(ends))
    out = []
    for e in range(0, CELL, STEP):
        k, w = divmod(e, BLOCK)
        x = ends[k] + up((w + STEP) * (ends[k + 1] - ends[k]), BLOCK) - complement(b, e)
        assert x > 0
        out.append(x)
    return tuple(out)


@cache
def tangent(loss, slope):
    result = 0
    decay = exp_up(F(-STEP * slope, N))
    y = P
    for x in cells(loss):
        result = max(result, x * y)
        y = up(y * decay, P)
    return F(result, P**2)


@cache
def angular(loss):
    r = parameters(loss)[0]
    mag = [ceil(P**2 * ((r**k + r**-k) / 2) ** 2) for k in range(65)]
    out = []
    for j in range(M // 4 + 1):
        v = [
            root_up(x - (P - cos_range(2 * j * k, M)[1]) * P // 2)
            for k, x in enumerate(mag)
        ]
        w = 0
        for i in {j, M // 2 - j}:
            low = isqrt(int((1 + r * r) * P**2 - 2 * r * cos_range(i, M)[1] * P))
            assert low > 0
            w += (1 if i in (0, M // 2) else 2) * up(P**2, low)
        mean = (
            sum(v[i] * n for i, n in sing.items()) / 64 * 32
            + sum((v[i] + v[j]) * n for (i, j), n in pair.items()) / 4096 * 48
        ) / (128 * P)
        out.append((v, w, mean))
    return out


@cache
def columns(loss, r):
    rho = parameters(loss)[0]
    factor = 128 * (rho**2016 + rho**2081) / (M * alpha**7)
    sums = [0] * 4
    for v, w, y in angular(loss):
        options = [y + r * 0.001]
        if r >= 10:
            options.extend([1.05, 1.14])
        if r >= 36:
            options.extend([1.21, 1.31])
        c = min(moment(v, r, t, 0)[0] for t in options)
        value = w
        for j in range(1, 4):
            value *= c
            sums[j] += value
    return tuple(
        F(ceil(factor * x * 10**50 / (P * 10 ** (12 * j))), 10**50)
        for j, x in enumerate(sums)
    )


def known(loss, e):
    assert 0 < e <= CELL and e % STEP == 0
    return F(max(cells(loss)[: e // STEP]), P)
