from fractions import Fraction as F
from functools import cache
from math import comb

from five_inputs import t
from witnesses import ATOM, FACTOR, Q


@cache
def penalty(rank, r, separate=True):
    a = ATOM**rank * (F(10**r - 1, 9) if separate else F(19**r - 1, 18))
    h = (0, 1, 60, 7200, 864000)[r]
    return FACTOR * (a + F(12 * (2 * h + 1) ** r, Q**4))


@cache
def errors(rank):
    a, b, c, d = (penalty(rank, r) for r in range(1, 5))
    diagonal = F(416, 224**2) * penalty(rank, 3, False)
    return (
        0,
        43 * a,
        381 * b + 2 * 43**2 * a,
        20000 * c + 3 * 43**3 * a,
        145000 * d + 332000 * (b + diagonal) + 4 * 43**4 * a,
    )


def excess(rank, p, raw):
    return sum(
        comb(4, r)
        * t.root(
            raw ** (4 - r)
            * (224**4 * 43 ** (4 - r) * min(43**r, errors(rank)[r] / p)) ** r,
            4,
        )
        for r in range(1, 5)
    )
