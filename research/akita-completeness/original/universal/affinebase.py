from fractions import Fraction as Q
from functools import cache

from twolists import (
    ONE,
    UNIT,
    beta,
    cover,
    delta,
    eta,
    limits,
    log_upper,
    m4,
    m5,
    major,
    opening,
    power,
    profile,
    q,
    rho,
    scale,
    t,
    up,
)

assert __debug__


@cache
def exponent(g, y, stop):
    return tuple(power(t * g[i] / UNIT) for i in range(y, stop + 1))


def grid_price(p, g, y, n, w, l, j):
    assert min(p) >= 0 and sum(p) > 0 and 0 <= y and 0 <= l and 104 + l <= j
    opts = cover()[1] if w == 60 else ((0, 0),)
    mu = m5 if n == 5 else m4
    f = exponent(g, y, y + (j if w == 60 else l))
    denom = ONE * sum(p)
    values = []
    for s, u in opts:
        end = min(l, j - u)
        if end < 0:
            continue
        raw = sum(v * f[i + u] for i, v in enumerate(p[: end + 1]))
        if raw:
            values.append(Q(log_upper(raw, denom), scale) - t * mu * s / 10**10)
    return max(values)


@cache
def worst(n, k, w, h):
    l, j = limits(n, k)
    y = up(h, 50)
    g = tuple(major(w, False, y + (j if w == 60 else l)))
    return max(
        grid_price(profile(n, k, m1, m2), g, y, n, w, l, j)
        for m1 in range(n - 2 * k + 1)
        for m2 in range(k + 1)
    )


def score(regions):
    assert sum(count for count, *_ in regions) == 512
    prices = [worst(n, k, w, h) for _, n, k, w, h in regions]
    prior = sum(count * v for (count, *_), v in zip(regions, prices, strict=True))
    total = (opening() + prior + beta) / (t * 512) + Q(5, 100000)
    print(total, float(total), float(prior), list(map(float, prices)), flush=True)
    assert total < Q(370, 1000)


def main():
    assert eta ** (128 * 300) < rho
    score(
        (
            (80, 5, 1, 60, 2400),
            (160, 4, 1, 60, 2650),
            (32, 5, 2, 25, 2650),
            (240, 5, 2, 25, 2400),
        )
    )
    score(
        (
            (80, 5, 1, 60, 2100),
            (128, 4, 1, 60, 2350),
            (32, 4, 1, 60, 3250),
            (32, 5, 2, 25, 2950),
            (240, 5, 2, 25, 2700),
        )
    )

    def bit(n):
        return Q(1, 1 << n)

    loss = (
        512 * bit(161)
        + 30 * Q(144 * 81**2, q**8)
        + rho * (bit(148) + bit(151) + 2 * (512 + 240) * bit(delta) + bit(beta))
    )
    print("loss", float(loss * 2**136), flush=True)
    assert loss < Q(45, 100000) * bit(136)


if __name__ == "__main__":
    main()
