from fractions import Fraction as F
from functools import cache
from math import ceil

from cover import amounts, layouts

from certificate import (
    S,
    alpha,
    baseline,
    centers,
    coefficients,
    correction,
    d,
    den,
    deterministic,
    floor,
    g,
    gamma,
    grid,
    halves,
    m,
    offset,
    prices,
    qf,
    unsplit,
)

choose = F(1003291, 10**6)
density = choose * F(2**32, qf) ** 1280
knee = floor + (F(4, 5) * g / alpha - baseline) / unsplit
loss = []
half_loss = []
clip = 6200
for i, p in enumerate(prices):
    a, b, c = centers[i]
    cost = 0
    for t, n in enumerate(grid):
        u = t - 4816
        polynomial = sum(
            x * u**j * 400 ** (4 - j) for j, x in enumerate(coefficients[i])
        )
        cost += n * max(
            0, (p[t] - a) * den, polynomial - c * den - int(den * offset[i])
        )
    loss.append(F(cost, den * 16**128))
    half_loss.append(
        F(sum(n * max(0, p[2 * t] - b + 1) for t, n in enumerate(halves)), 16**64)
    )

expected = F(sum(n * (clip - min(t, clip)) for t, n in enumerate(grid)), 16**128)
keys = set(layouts())
print("layouts", len(keys))
slopes = {}
for i, k in sorted(set().union(*(set(amounts(key)) for key in keys))):
    p = prices[i]
    t0 = k * 4816 // m[i]
    s = p[t0 + 1] - p[t0]
    intercept = max(s * t - (p[t] - p[0]) for t in range(14337))
    h = m[i] * intercept + s * (m[i] - 1)
    assert h >= 0 and s > 0 and 0 < k <= m[i]
    assert all(
        s * u - h <= m[i] * (p[u // m[i]] - p[0]) for u in range(14336 * m[i] + 1)
    )
    slopes[i, k] = s, h
    print(
        "band/copies",
        i,
        k,
        "slope",
        s,
        "intercept",
        h,
        "nominal total",
        s * 4816 * k - h,
    )


@cache
def evaluate(key):
    blocks, rows = key
    cap = 0
    grid_cost = F(0)
    for (i, k), n in amounts(key).items():
        s, h = slopes[i, k]
        cap += 8 * n * (k * s * clip - h)
        grid_cost += 8 * n * k * (s * expected + loss[i] / unsplit)
    for b, rs in [(b, range(10)) for b in blocks] + list(rows):
        if b in (0, 1, 2, 3, 4, 5, 10, 11):
            grid_cost += sum(
                8 * half_loss[int(j >= 80) + int(j >= 240) + int(j >= 272)] / unsplit
                for r in rs
                for j in [(3312 + 80 * b + 8 * r) % 512]
            )
    if 19 in blocks:
        assert cap <= 28 * 10**9
        grid_cost += 28 * 10**9 - cap
        cap = 28 * 10**9
    assert 0 <= cap and knee + cap < S / d
    assert d * g <= 5 * alpha * unsplit * (S - d * (knee + cap))
    return cap - ceil(density * grid_cost), cap, ceil(density * grid_cost)


exception = choose * (
    F(2, 2**128)
    + F(1, 2**338)
    + F(1, qf**128)
    + F(24, qf**4)
    + F(4, qf**1024)
    + F(3, 2**767)
    + F(1, 2**129)
    + F(2, 2**19450)
)
assert exception < F(1, 2**90)
for k in sorted(keys, key=lambda candidate: (evaluate(candidate), candidate))[:6]:
    print(k, evaluate(k))
saving = min(map(evaluate, keys))[0]
value = (
    5 * gamma * (S - d * (knee + saving)) / g
    + correction
    + deterministic * (F(1, 2**76) + exception)
)
print("ceiling ppb", ceil(value * 10**9))
assert len(keys) == 151 and saving == 2292322706 and ceil(value * 10**9) == 12328955858
