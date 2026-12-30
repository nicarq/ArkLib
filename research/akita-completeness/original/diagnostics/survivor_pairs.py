from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import comb, floor

assert __debug__


def _cap(budget, maximum, half, size):
    assert maximum < 2 * half
    best = 0
    for k in range(1, min(size, floor(budget / half)) + 1):
        for d in range(1, k + 1):
            rest = budget - (k - d) * half
            right = min(maximum, Fraction(rest, d))
            for x in (half, right):
                cross = d * (rest - d * x) / (2 * half - x)
                best = max(best, comb(k, 2) + min(k * (size - k), floor(cross)))
    return min(best, comb(size, 2))


def _check():
    for entries in combinations_with_replacement(range(8), 6):
        count = sum(x + y >= 8 for x, y in combinations(entries, 2))
        assert count <= _cap(sum(entries), 7, 4, 6)

    budget = 9 * 6875
    top = 2 * 6875
    half = 6965
    assert _cap(budget, top, half, 512) == 382
    assert _cap(budget, top, half - 45, 512) == 764
    assert _cap(budget, top - 1, half, 512) <= 381
    assert floor(2 * Fraction(budget - 2 * (top - 1), 2 * half - top + 1)) < 381
    assert (budget - 2 * top + 2) // (2 * half - top) == 190
    excess = [0] * 1024
    for t in (64, 192):
        excess[t] = excess[t + 512] = 6875
    for t in range(320, 396):
        excess[t] = excess[t + 512] = 90
    for t in range(57):
        excess[t], excess[t + 512] = 120, 60
        excess[t + 448], excess[t + 960] = 60, 120
    costs = [sum(x for t, x in enumerate(excess) if (t + 64) // 128 == g) for g in range(9)]
    assert max(costs) <= 6875
    e = [excess[t] + excess[t + 512] for t in range(512)]
    assert sum(x + y >= 13930 for x, y in combinations(e, 2)) == 381
    print("1716 reduced vectors, nine budgets", costs, "381 pairs")


if __name__ == "__main__":
    _check()
