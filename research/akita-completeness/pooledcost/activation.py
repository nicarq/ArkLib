from fractions import Fraction as F
from math import ceil

from certificate import (
    S,
    alpha,
    baseline,
    budgets,
    cells,
    centers,
    correction,
    d,
    deterministic,
    floor,
    g,
    gamma,
    grid,
    prices,
    qf,
    unsplit,
    whole,
)

knee = floor + (F(4, 5) * g / alpha - baseline) / unsplit
bound = 5 * gamma * (S - d * knee) / g
assert all(whole[b] == 10 for b in (12, 13, 19, 20, 21, 22))
assert {(15808 + 128 * c) // 1024 for c in range(32, 60)} == {19, 20, 21, 22}
assert all((15808 + 128 * c) % 1024 <= 960 for c in range(32, 60))

total_cap = 800 * 10**6
assert floor < knee and knee + total_cap < S / d
assert d * g <= 5 * alpha * unsplit * (S - d * (knee + total_cap))
grid_loss = {}
for cap in (total_cap // 80, total_cap // 160):
    for i, psi in enumerate(budgets):
        charge = 0
        assert len(psi) == len(grid)
        for t, n in enumerate(grid):
            positive = max(0, prices[i][t] - centers[i][0])
            assert positive <= unsplit * psi[t]
            saving = min(cap, int(psi[t] - positive / unsplit))
            charge += n * (cap - saving)
        grid_loss[cap, i] = F(charge, 16**128)

options = [(12,)] + [(13, b) for b in range(19, 23)]


def missing(blocks):
    cap = total_cap // (80 * len(blocks))
    assert cap * 80 * len(blocks) == total_cap
    return sum(grid_loss[cap, i] for b in blocks for i in cells[80 * b : 80 * b + 80])


selection = F(1003291, 1000000)
density = selection * F(2**32, qf) ** 1280
assert selection > 1 / ((1 - F(32792826, 10**10)) * (1 - F(15, 10**10)))
missing_cap = ceil(density * max(map(missing, options)))
assert missing_cap < total_cap
exception = selection * (F(1, 2**128) + F(12, qf**4) + F(1, qf**1024))
assert exception < F(1, 2**90)
value = (
    bound
    - 5 * gamma * d / g * (total_cap - missing_cap)
    + correction
    + deterministic * (F(1, 2**76) + exception)
)
print("maximum expected shortfall ceiling", missing_cap)
print("activated comparison ppb", ceil(value * 10**9))
assert ceil(value * 10**9) == 12355084543
