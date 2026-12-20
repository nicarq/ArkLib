import sys
from fractions import Fraction as F
from functools import cache
from math import ceil, comb, factorial, isqrt
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "residue"))
from verify import GRID, cos_bound

Q = 2**32 - 99
T = F(251, 250)


def ceiling(x):
    return F(ceil(x * 2**96), 2**96)


def radical(x):
    return F(isqrt(ceil(x * 2**192) - 1) + 1, 2**96)


@cache
def code(n, r):
    if r == n:
        return (1,) + (0,) * n
    if r == 0:
        return tuple(comb(n, i) for i in range(n + 1))
    k = n // 2
    out = [0] * (n + 1)
    if r >= k:
        for i, w in enumerate(code(k, r - k)):
            out[2 * i] = w
    else:
        for i, w in enumerate(code(k, r)):
            for j in range(k - i + 1):
                out[i + 2 * j] += (w << i) * comb(k - i, j)
    assert sum(out) == 2 ** (n - r)
    return tuple(out)


@cache
def collision(r):
    a = code(128, r)
    count = sum(
        a[2 * j] * comb(2 * j, j) * comb(128 - 2 * j, 31 - j) for j in range(32)
    )
    return min(F(1), F(count, 2**196), F(2 ** (128 - r), 2**98))


@cache
def digit(r):
    coeff = []
    for k in range(16):
        intervals = [
            sorted((2 * x * x - 43) ** r * c for c in cos_bound(32 * x * k))
            for x in range(-8, 8)
        ]
        ends = map(sum, zip(*intervals))
        coeff.append(ceiling(F(max(map(abs, ends)), 16 * 2**r * GRID)))
    assert sum((2 * x * x - 43) for x in range(-8, 8)) == 0
    if r == 1:
        coeff[0] = F()
    return coeff


def parts(n, cap=4):
    if n == 0:
        yield ()
    for a in range(1, min(n, cap) + 1):
        for p in parts(n - a, a):
            yield (a,) + p


def product_of(items):
    ret = 1
    for x in items:
        ret *= x
    return ret


def bias(h):
    if h == -1:
        return F()
    assert h >= 1
    parity = F(2**32, Q) ** 512 * collision(121)
    return ceiling(max(contraction(h) / T, radical(parity) if h == 1 else parity))


def slots(p):
    return [z // 48 for b in range(12) if (z := 1024 * b + p) // 16 % 3 == 0]


@cache
def colex_price(values):
    rank = 2**98
    forced = F(1)
    total = F()
    for k in range(31, 0, -1):
        if not rank:
            break
        n = max(i for i in range(k, 129) if comb(i, k) <= rank)
        moments = [1] + [0] * k
        for x in values[:n]:
            moments = [a + b * x for a, b in zip(moments, [0] + moments)]
        total += moments[k] * forced
        rank -= comb(n, k)
        forced *= values[n]
    assert rank == 0
    return total / 2**98


@cache
def one_slot():
    cos = [1000, 925, 708, 383, 0, 383, 708, 925]
    assert all(
        sum(cos[(x + j * v) % 8] for j in range(4)) <= 4 * 900
        for x in range(8)
        for v in range(1, 8)
    )
    assert all(sum(cos[::v]) <= len(cos[::v]) * 630 for v in (1, 2, 4))
    values = (F(1),) * 7 + (F(9, 10),) * 16 + (F(63, 100),) * 105
    return T * F(2**32, Q) ** 512 * colex_price(values)


@cache
def contraction(h):
    cos = [1000, 925, 708, 383, 0, 383, 708, 925]
    out = []
    for step in (1, 2, 4):
        lo = []
        for c0 in cos[::step]:
            x = F(245 * h * (1000 - c0), 10**6)
            lo.append(1 / sum(x**k / factorial(k) for k in range(18)))
        out.append(sum(lo) / len(lo))
    ratio = F(ceil(max(out) * 10**7), 10**7)
    return min(one_slot(), T * F(2**32, Q) ** 512 * ratio**98)


def convolve(x, y):
    return tuple(
        sum(comb(k, i) * x[i] * y[k - i] for i in range(k + 1)) for k in range(len(x))
    )


def product(xs, n):
    row = (1,) + (0,) * n
    for x in xs:
        row = convolve(row, x)
    return row


def weighted(scalar):
    return product(
        [tuple(x * w**k for k, x in enumerate(scalar)) for w in [1] * 32 + [2] * 96],
        len(scalar) - 1,
    )
