from functools import cache
from itertools import accumulate

from rowanchor import overhead
from traceplane import (
    C,
    F,
    J,
    P,
    charge,
    endpoints,
    grade,
    inflation,
    limits,
    mass,
    pp,
    profiles,
    settings,
    theta,
)

assert __debug__
epsilon = F(".01")
alpha = 1 - epsilon
cap = 20
total = 72
delta = 17


def plans():
    for m, a, b in [
        (3, 7, 23),
        (3, 8, 23),
        (3, 9, 23),
        (3, 18, 23),
        (3, 20, 22),
        (4, 6, 18),
        (5, 5, 14),
        (5, 4, 9),
        (6, 4, 12),
        (7, 3, 6),
        (7, 4, 10),
        (8, 3, 7),
        (9, 3, 5),
        (10, 3, 5),
        (12, 2, 3),
        (14, 2, 3),
        (17, 2, 2),
        (18, 2, 2),
        (22, 2, 2),
        (23, 2, 2),
        (24, 2, 2),
        (31, 2, 4),
        (32, 2, 2),
    ]:
        n, z = divmod(64 - a - b, m - 2)
        yield (a, b) + (n,) * (m - 2 - z) + (n + 1,) * z


@cache
def cut(x):
    assert sum(x) == 64 and min(x) >= 2
    p = [F(1, n) for n in x]
    weights = [
        max(2 / (a + b - 2 * a * b) if i != j else 1 / a for j, b in enumerate(p))
        for i, a in enumerate(p)
    ]
    worst = []
    mean = []
    for n, k in zip(x, weights, strict=True):
        worst.extend([k * k] + [0] * (n - 1))
        mean.extend([k] * n)
    tail = max(u / i for i, u in enumerate(accumulate(worst[1:]), 1))
    d = max(0, worst[0] - tail)
    worst[0] -= d
    A = d / 2 + max(u / i for i, u in enumerate(accumulate(worst), 1))
    E = max(u / i for i, u in enumerate(accumulate(mean), 1))
    return overhead(2 * len(x)), A, E


@cache
def trial(t, p, angular, n, L, paired=False):
    assert (2 * t * p) ** 2 * cap / 2 < 1
    values = []
    for x in plans():
        if angular and len(x) > 5:
            continue
        h, A, E = cut(x)
        y = (p * t) ** 2 * A * cap / 2
        if y < 1:
            coeff = E * (p * t) ** 2 / (2 * (1 - y))
            surcharge = (
                max(F(".127") * t * t / (epsilon * alpha) - delta * coeff, 0)
                * L
                / delta
                if paired
                else 0
            )
            values.append(n * h + coeff * L + surcharge)
    return min(values)


@cache
def price(t, g, n, angular, tail):
    p = F(".283") if angular else F(".2625")
    A, L, _, _ = limits(g, n, tail)
    f = 10 if n else 6
    s = 2 * t * p
    f0 = pp.root(F(L, 2))
    assert f < f0 and s * f0 < 1
    old = p * t * A + (pp.lg(1 / (1 - s * f0)) - s * f0) * L / (2 * f0 * f0)
    new = (
        (pp.lg(1 / (1 - s * f)) - s * f)
        * (L + 295 + 120 * n * g / (1 - g))
        / (2 * f * f)
    )
    new += trial(t, p, angular, 12 - n, total, True)
    if not angular:
        new += pp.rates[-1][1]
    if n:
        assert not angular
        new += (1 - g) * trial(t / (1 - g), p, False, n, n * cap)
    return old - alpha * new


@cache
def budget(i, h, j):
    P.steps = P.steps[:i] + (j,) + P.steps[i + 1 :]
    grade.cache_clear()
    t, g, n = grade(i, h)
    base = min(
        price(t, g, n, a, z)
        for a in range(1 if n else 2)
        for z in (0, 1)
        if (
            2 * t * (F(".283") if a else F(".2625")) * pp.root(F(limits(g, n, z)[1], 2))
            < 1
        )
    )
    delta, cost = charge(t)
    return (
        t,
        base + inflation(t) - t * mass * cost - 12 * F(".45") * epsilon,
        t * delta / theta,
    )


def prove():
    data = {}
    old = P.steps
    try:
        with settings():
            C.Jbound = J
            for e, r, h, i, j, x, q, saving in endpoints():
                t, b, d = budget(i, h, j)
                if e == 1:
                    q = profiles[r][1]
                    assert 2 * alpha * mass < F(".525")
                slack = b + t * mass * (2 * q * alpha + saving) - d * (F("7.03") + x)
                limit = slack + F(".15")
                key = e, r
                data[key] = min(data.get(key, (F(1000),)), (limit, i, j, t))
    finally:
        P.steps = old
        grade.cache_clear()
    for k, v in sorted(data.items()):
        print(k, float(v[0]), v[1:])
        assert v[0] >= 0
    for logbound, digits in [(F("90.84"), 130), (F("75.89"), 108)]:
        assert 2 * P.upper(-logbound) * 2**digits < 1


if __name__ == "__main__":
    prove()
