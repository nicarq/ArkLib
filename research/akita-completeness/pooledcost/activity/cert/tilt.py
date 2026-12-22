from fractions import Fraction as F
from functools import cache
from math import ceil, comb

from observations import U, atom, book, lane_cost, lane_density, t, uniform


def up2(x):
    return F(ceil(x * 2**240), 2**240)


@cache
def balancing(j, k):
    return sum(comb(j, i) for i in range(j + 1) if (2 * i - j) % k == 0)


def remaining(m, r, v, k):
    return sum(
        comb(m, i) * v**i * F(balancing(i + r, k), 2 ** (i + r)) for i in range(m + 1)
    )


def binbound(v):
    return min(
        F(1),
        up2(
            sum(
                comb(63, j) * comb(j, j // 2) * v**j * (1 - 2 * v) ** (63 - j)
                for j in range(0, 64, 2)
            )
        ),
    )


def hull(x, avg):
    vals = []
    for i, y in enumerate(x):
        if i == avg:
            vals.append(y)
        for j, z in enumerate(x[:i]):
            if j <= avg <= i:
                vals.append((y * (avg - j) + z * (i - avg)) / (i - j))
    return min(vals)


@cache
def estimate(h, k, rate):
    v = F(rate, 1000)
    out = remaining(h, 0, v, k) ** 127 / (v**31 * 2**98) ** h
    factors = []
    for m in range(h, 1, -1):
        probs = [
            v * remaining(m - 1, r + 1, v, k) / remaining(m, r, v, k)
            for r in range(h - m + 1)
        ]
        if len(probs) == 1:
            p = probs[0]
            w = up2(comb(127, 31) * p**31 * (1 - p) ** 96)
        else:
            minimum = hull([p * (1 - p) for p in probs], F(31 * (h - m), 127))
            w = binbound(minimum)
        factors.append(w)
        out *= w
    return F(ceil(out * 2**360), 2**360), factors


@cache
def prime(t):
    f = (lane_cost(8) / lane_cost(16)) ** 8
    powers = [F(1)] + [t0(2**i, t) for i in range(1, 7)]
    loss = 1 + sum(
        (powers[i - 1] - powers[i - 2]) * min(F(1), (2 ** (8 - i) - 1) * f)
        for i in range(2, 8)
    )
    return loss**t


def t0(z, e):
    return t.root(F(z), e, 2**200)


@cache
def read_ceiling(power=12):
    assert power in (2, 4, 6, 8, 10, 12)
    f = book.digit_phi()
    ratios = [
        sum(f[(x - y * 8) % 128] for y in range(16)) / (U * lane_cost(16))
        for x in range(8)
    ]
    assert ratios[4] == 1 and max(ratios) == 1
    base = F({2: 694, 4: 510, 6: 502, 8: 501, 10: 501, 12: 501}[power], 1000)
    for i, y in enumerate(ratios):
        assert y**power <= base - (1 - base) * F(book.cos_bound(64 * i)[1], book.GRID)
    return t.root(base, power, 2**200)


@cache
def sparse(h, power=12):
    hi = estimate(
        h, 16, {2: 804, 4: 536, 6: 456, 8: 418, 10: 397, 12: 383, 14: 374}[h]
    )[0]
    lo = min(hi, uniform(h, 16))
    layers = []
    for k in (2, 4, 8):
        layers.append(atom(h, k) * lane_cost(k) ** 128)
    small = read_ceiling(power)
    for r in range(1, 17):
        rec = max(F(1), t.root(prime(r), r, 2**200))
        u = lo * lane_density(r) * (rec - 1 + small**8) ** r
        sub = []
        for mode in (0, 2, 4, 8):
            b = 1 if not mode else lane_cost(mode)
            lane = u if not mode else min(u, atom(h, mode) * small ** (8 * r))
            sub.append(lane * b ** (8 * (16 - r)))
        layers.append(
            comb(16, r)
            * lane_cost(16) ** (8 * r)
            * min(u * lane_cost(8) ** (8 * (16 - r)), sum(sub))
        )
    return sum(layers), layers
