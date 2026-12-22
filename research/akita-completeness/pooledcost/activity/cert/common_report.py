from fractions import Fraction as F
from math import ceil, floor

from observations import g
from surcharge import absorbed

TIGHT = (0, 5, 10, 15, 20, 25, 30, 35, 40, 45, 50, 55, 60, 66)
BALANCED = (0, 8, 16, 24, 32, 40, 48, 56, 66)
PPB = 10**9


def compare(caption, values, adjusted=False):
    m, x = map(max, zip(*values))
    discount = 1 - absorbed(8) if adjusted else 1
    budget = F(3964740, PPB) * discount
    limit = max([0] + [a for a in range(1, 1041) if g(F(a, 1000)) * m / PPB <= budget])
    joint = F(1, PPB) + F(200, 199) * (
        F(1, 65536) + g(F(limit, 1000)) * m / PPB / discount
    )
    print(
        "summary",
        caption,
        m,
        x,
        "balance",
        floor(PPB * budget) - x,
        "threshold",
        limit,
        "joint",
        ceil(PPB * joint),
        flush=True,
    )
