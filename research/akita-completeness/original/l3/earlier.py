"""Bounds for the first two Z₂ planes from 10–13 disjoint rows of T₁ digits."""

from fractions import Fraction as Q
from functools import cache
from math import ceil, comb

from certificate import P, cos_range, root_up, sin_range

assert __debug__
G = Q(993612, 10**6)
OUTPUTS = 128
WEIGHT_SUM = 224
WEIGHT_SQ = 416
BUDGET = {
    10: (129, 184, 223, 9980, 1360000),
    11: (136, 197, 239, 9900, 990000),
    12: (142, 209, 253, 9840, 780000),
    13: (148, 221, 268, 9800, 620000),
}
RADIUS = {10: (7, 7, 5), 11: (6, 7, 5), 12: (6, 6, 4), 13: (5, 6, 4)}


def times(x, y):
    return [
        sum(a * b for a, b in zip(x[: k + 1], y[k::-1], strict=True)) for k in range(32)
    ]


@cache
def coefficient(n, w):
    t = [Q(2)] + [Q(0)] * 31
    u = [Q(1), w] + [Q(0)] * 30
    for _ in range(2, n + 1):
        t, u = (
            u,
            [u[0]] + [u[i] + w * u[i - 1] - (w - 1) * t[i - 1] for i in range(1, 32)],
        )
    assert min(u) >= 0
    while n < 128:
        u = times(u, u)
        n *= 2
    return u[31]


def support(m):
    a, n, b, *_ = BUDGET[m]
    s, r, t = RADIUS[m]
    for length in (2, 4, 8, 16, 32, 64, 128):
        assert coefficient(length, Q(1)) == comb(128, 31)
        if length > 2:
            w = Q(s * s + 1, 2 * s)
            assert coefficient(length, w) ** m * 2**164 < s ** (a + 1) * 2 ** (98 * m)
        v, lim = (t, b) if length == 2 else (r, n)
        assert coefficient(length, Q(v)) ** m * 2**164 < v ** (lim + 1) * 2 ** (98 * m)
    assert 3 * 127 < 2**9


def abs_hat(f, k):
    def part(root):
        lo = hi = 0
        for j, y in enumerate(f):
            a, b = root(4 * k * j)
            lo += min(a * y, b * y)
            hi += max(a * y, b * y)
        return max(-lo, hi)

    return Q(root_up(part(cos_range) ** 2 + part(sin_range) ** 2), len(f) * P)


def certify_tables():
    z = [
        ((a + 8) % 16 - 8) ** 2 + (((a + 8) // 16 + 8) % 16 - 8) ** 2 - 43
        for a in range(256)
    ]
    assert sum(z) == 0
    u = [abs_hat(z, i) for i in range(256)]
    v = [abs_hat([x * x for x in z], i) for i in range(256)]
    assert u[128] == Q(1, 2) and v[0] == Q(1513, 2)
    assert sum(u) < 112 and sum(v) < 8460
    assert u[1] + u[129] < Q("13.214") and u[2] + u[130] < Q("3.41")
    assert u[129] + u[130] < Q(1, 4) and u[3] + u[131] < 2
    assert v[1] + v[129] < 125
    for i in range(256):
        r = min(i, 256 - i)
        h = abs_hat([1] * 16, i)
        assert h <= G ** min(r * r, 64)
        if 124 <= i <= 132:
            assert h <= Q(1, 15)
    assert abs_hat([1] * 16, 128) == 0
    print("harmonic checks passed")


def compute(m):
    a, n, b, mu, var = BUDGET[m]
    d = 31 * m
    u = Q("13.214")
    mean = 256 * u * (Q(1, 2) * G**d + Q(3, 2) * G ** (2 * d)) + 112 * 224 * G ** (
        4 * d
    )
    assert mean <= mu - 9632
    diag = (
        416 * Q(1513, 2)
        + 2 * 125 * 128 * (G**d + 3 * G ** (2 * d))
        + 8460 * 416 * G ** (4 * d)
    )

    def main(t):
        def f(x):
            return G**x + 3 * G ** (2 * x)

        return 256 * u * u * (f(2 * d - 2 * t) + f(2 * d + 2 * t))

    fraction = Q(30 * d, a)
    pairs = fraction * main(a) + (127 - fraction) * main(0)

    def residual(c):
        return (
            Q(1, 4)
            + 2 * 112 * Q(1, 15) ** m
            + G**d
            + 112**2 * G ** (16 * (d - c))
            + 8 * 112 * G ** (9 * (d - c))
            + 8 * Q("3.41") * u * G ** (5 * d - 4 * a)
            + 4 * Q("3.41") ** 2 * G ** (8 * (d - a))
        )

    rest = 224**2 * residual(n) + 128 * 4 * residual(b)
    v = diag + pairs + rest
    shifted = v + 2 * mean * (mu - 9632) + (mu - 9632) ** 2
    print(
        m,
        "mean",
        ceil(mean + 9632),
        "diag",
        ceil(diag),
        "pairs",
        ceil(pairs),
        "rest",
        ceil(rest),
        "total",
        ceil(shifted),
        "limit",
        var,
    )
    assert shifted <= var


if __name__ == "__main__":
    certify_tables()
    for m in BUDGET:
        support(m)
        compute(m)
