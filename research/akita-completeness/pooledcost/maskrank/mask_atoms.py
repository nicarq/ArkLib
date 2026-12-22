from fractions import Fraction as F
from functools import cache
from math import ceil, comb

from rowbounds import upper_root

ROWS = 42
LIMIT = 2**98
UNIT = 2**100
SCALE = 2**80
TAPS = (22, 23, 26, 27, 28, 29, 30, 31)
CONFIG = (
    (22, 9, 1),
    *[
        (t, r, a)
        for t in TAPS
        for r, a in (((7, 2), (5, 1)) if t < 26 else ((8, 2), (7, 1)))
    ],
)


@cache
def prefixes(t):
    counts = [0] * (t + 1)
    n = LIMIT
    r = 31
    for i in reversed(range(t, 127)):
        if n >= comb(i, r):
            for k in range(max(0, r + t - i), min(t, r) + 1):
                counts[k] += comb(t, k) * comb(i - t, r - k)
            n -= comb(i, r)
            r -= 1
        assert r >= 0
    assert 0 <= n <= comb(t, r)
    assert sum(counts) + n == LIMIT
    return tuple(counts), n


@cache
def signs(n, t, k):
    return F(
        sum(
            comb(n, i) * k**i * (t - k) ** (n - i) * comb(i, i // 2) * 2 ** (n - i)
            for i in range(n + 1)
        ),
        (2 * t) ** n,
    )


@cache
def signed_count(ell, j, w):
    return abs(
        sum(
            (-1) ** i * comb(w, i) * comb(ell - w, j - i)
            for i in range(max(0, j + w - ell), min(w, j) + 1)
        )
    )


@cache
def parity(t, k, ell):
    return tuple(
        sum(
            comb(t - ell, k - j) * signed_count(ell, j, w)
            for j in range(max(0, k + ell - t), min(ell, k) + 1)
        )
        for w in range(ell + 1)
    )


@cache
def atom(n, t, k, ell):
    weights = parity(t, k, ell)
    assert weights[0] == comb(t, k)
    opt = F(1)
    for h in range(21):
        coeff = sum(comb(ell, w) * z**h for w, z in enumerate(weights))
        cost = F(coeff, 2**ell * weights[0] ** h) * signs(n - h, t, k) ** ell
        opt = min(opt, cost)
    return opt


@cache
def exceptional(r, b):
    assert 0 <= r <= 10 and r < b <= 31
    power = 16 * (3 * (11 - r) - 1) * (b - r)
    return upper_root(F(2**51 * comb(11, r), 2**power), b, UNIT)


@cache
def marginal(t, r, a, k):
    assert 0 <= r <= 10 and r < t <= 31 and 0 <= k <= t and a in (1, 2)
    n = a * ROWS
    p = min(
        [F(1)]
        + [atom(n, t, k, t - b + 1) + exceptional(r, b) for b in range(r + 1, t + 1)]
    )
    return upper_root(p, ROWS, UNIT)


@cache
def risk(t, r, a):
    counts, _ = prefixes(t)
    result = sum(c * marginal(t, r, a, k) for k, c in enumerate(counts) if c) / LIMIT
    return F(ceil(SCALE * result**ROWS), SCALE)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert comb(126, 31) < LIMIT < comb(127, 31)
    print("length, incomplete supports and complete supports")
    for t in TAPS:
        counts, left = prefixes(t)
        print(t, left, sum(counts))
    print("length, module cap, copies, mass upper in units of 2^-80")
    for t, r, a in CONFIG:
        print(t, r, a, ceil(SCALE * risk(t, r, a)))
