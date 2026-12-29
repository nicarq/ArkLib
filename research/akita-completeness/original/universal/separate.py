import sys
from fractions import Fraction as Q
from functools import cache
from math import log2
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "l3"))
from propagate import ONE, TABLE, exp2up, up
from repeat import distribution
from tiles import COUNTS, UNIT, quantile, square_cdf

assert __debug__
scale = 10**8


@cache
def masses(n):
    end = quantile(n)
    c = square_cdf(n)
    return tuple(
        c[min(k, end)] - (c[k - 50] if k else 0)
        for k in range(0, 50 * up(end, 50) + 1, 50)
    )


def log_upper(y, x):
    proposal = int(scale * (log2(y) - log2(x)))
    offset = max(1, 2 + proposal // scale)
    while y * exp2up(offset - Q(proposal, scale)) > (x * ONE << offset):
        proposal += 1
    return proposal


def price(n, r, a, b, delta, k, mu, v):
    c = masses(n)
    assert sum(c) == square_cdf(n)[quantile(n)]
    L = [max(0, round(UNIT * (512 * n - log2(h) - delta) / a)) for h in c]
    mode = c.index(max(c))
    L[:mode] = [0] * mode
    assert L == sorted(L)
    M = sum(h * exp2up(Q(a * t, UNIT)) for h, t in zip(c, L))
    H = log_upper(M, ONE << 512 * n)
    width = k * 50
    steps = 57360 // width + 4
    assert (steps - 1) * k + up(r, 50) + len(c) <= len(TABLE)

    def target(j):
        start = j * k + up(r, 50)
        z = max(TABLE[start + i] - t for i, t in enumerate(L))
        assert z >= 0
        return exp2up(b * Q(z, UNIT))

    points = [target(j) for j in range(steps)]
    assert points == sorted(points)
    h = points[1]
    slope = 2 * up(points[2] - h, 2)
    curvature = 0
    coeff = []
    for j in range(steps - 3):
        curvature = max(
            curvature, up(points[j + 3] - 2 * points[j + 2] + points[j + 1], 2)
        )
        assert h + slope // 2 >= points[j + 1]
        coeff.append((h + slope // 2, slope, curvature))
        h += slope
        slope += 2 * curvature
    den, law = distribution(mu, v)
    W = 0
    for t, y in law:
        idx, l = divmod(t, width)
        f, d, c2 = coeff[idx]
        W += y * (width**2 * f + d * width * l + c2 * l * l)
    J = log_upper(W, den * ONE * width**2)
    assert H >= 0 and J >= 0
    return Q(H, scale * a), Q(J, scale) / b


def check(g, A, B, a, b, params, mu, v):
    cols = [(80, 5, A), (160, 4, A + 224), (32, 5, B + 224), (240, 5, B)]
    assert COUNTS == [n for length, n, r in cols for _ in range(length)]
    result = [
        price(n, r, a, b, *param, mu, v)
        for (_, n, r), param in zip(cols, params, strict=True)
    ]
    image = Q(141, g * a) + sum(
        Q(length, 512) * u for (length, *_), (u, w) in zip(cols, result)
    )
    response = Q(141, 512) / b + sum(
        Q(length, 512) * w for (length, *_), (u, w) in zip(cols, result)
    )
    print(
        g,
        A,
        B,
        mu,
        v,
        float(image),
        float(response),
        float(image + response),
        flush=True,
    )
    assert image + response < Q(39, 40)
    assert 512 % g == 0 and g % 8 == 0
    groups = [
        {i for i in range(300) if (3312 + 8 * i) % 512 // g == j}
        for j in range(512 // g)
    ]
    assert sum(map(len, groups)) == 300
    assert max(map(len, groups)) <= 5 * g // 8
    print(
        "Distinct input rows by group",
        *(len({i // 10 for i in group}) for group in groups),
    )


if __name__ == "__main__":
    assert Q(2**32, 2**32 - 99) ** (128 * 300) < Q(1001, 1000)
    cost = (
        Q(1001, 1000) * (Q(1, 2**148) + Q(512, 2**160) + Q(1, 2**141))
        + Q(101, 100) ** 3 * Q(1, 2**141)
        + Q(39, 40) ** 4096
    )
    assert cost < Q(1, 2**139)
    check(
        32, 3000, 400, 20, Q(7, 10), [(8, 8), (10, 8), (10, 8), (10, 10)], 9900, 990000
    )
    check(
        64, 5800, 700, 10, Q(9, 10), [(8, 8), (10, 8), (10, 10), (10, 10)], 9900, 990000
    )
    check(
        64, 4800, 500, 10, Q(1), [(8, 8), (10, 10), (10, 10), (10, 10)], 10800, 800000
    )
    check(
        64, 5500, 500, 10, Q(9, 10), [(10, 8), (12, 8), (12, 10), (12, 8)], 9900, 990000
    )
    check(
        128,
        6200,
        800,
        8,
        Q(9, 10),
        [(10, 10), (12, 10), (12, 10), (12, 10)],
        9900,
        990000,
    )
    check(
        128, 5350, 400, 9, Q(1), [(10, 10), (11, 10), (12, 10), (12, 10)], 10800, 800000
    )
