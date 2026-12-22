from fractions import Fraction as F
from functools import cache
from itertools import product
from math import ceil, prod

from first_moment import (
    DIGITS,
    FIELD,
    GRID,
    bias,
    cos,
    middle_coeff,
    packed_sites,
)

if not __debug__:
    raise RuntimeError("Enable assertions to check the conditional mean.")

WEIGHTS = (245,) * 121 + (230, 230, 200, 200, 200, 118, 0)
SCALE = 10**12


@cache
def factor(w, x):
    lo, hi = cos(2 * x)
    assert 0 < lo <= hi <= GRID
    u = F(17 * w * (GRID - hi), 1000 * GRID)
    return ceil(SCALE / (1 + u + u**2 / 2 + u**3 / 6))


@cache
def group(weights):
    def values(d):
        if len(weights) == 1:
            return factor(weights[0], d[0]) * SCALE
        x, y = d
        return factor(weights[0], x + y) * factor(weights[1], y - x)

    grid = [values(d) for d in product(DIGITS, repeat=len(weights))]
    n = len(grid)
    mu = F(sum(grid), n * SCALE**2)
    assert mu <= 1
    variance = F(sum(a * a for a in grid), n * SCALE**4) - mu**2
    upper = F(6, 5) if len(weights) == 1 else F(11, 5)
    assert (n - 1) * variance < (upper - 1) ** 2
    return mu


def conditional():
    rows = [
        sum(0 <= (p + 1024 * b - 15808) // 128 <= 108 for b in range(30))
        for p in range(1024)
    ]
    assert min(rows) == 13
    assert len(WEIGHTS) == 128
    values = [
        prod(
            group(tuple(WEIGHTS[(i - j) % 128] for j in pair))
            for pair in packed_sites()
        )
        for i in range(128)
    ]
    loss = bias(44) * F(6, 5) ** 32 * F(11, 5) ** 48
    first = (
        4
        * (middle_coeff(1) + middle_coeff(127))
        * sum((2 - (i % 4 == 0)) * (FIELD * v + loss) for i, v in enumerate(values))
    )
    print("selected T1, first harmonic in millionths", min(rows), ceil(10**6 * first))
    assert first + F(17, 1000) + 1 < 38


if __name__ == "__main__":
    conditional()
