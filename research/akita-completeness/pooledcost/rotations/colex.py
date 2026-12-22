from fractions import Fraction as F
from itertools import pairwise
from math import ceil, comb

from law import cylinders

CELLS = 128
HITS = 31
MASS = 2**98
PARTS = tuple(cylinders(CELLS, HITS, MASS))
RATE = F(3, 5)
CEILING = F(3, 10)


def head_count(i, require_last):
    return sum(
        comb(n - i, k - i)
        for n, k, fixed in PARTS
        if k >= i and (not require_last or fixed)
    )


def check():
    assert PARTS[0] == (126, 31, ())
    assert sum(comb(n, k) for n, k, _ in PARTS) == MASS
    for n, k, fixed in PARTS:
        assert 0 < k < n <= 126 and k + len(fixed) == 31
        assert all(n < a <= 126 for a in fixed)
        assert (126 in fixed) == bool(fixed)
    regular = [
        F(comb(126, i) * head_count(i, False), MASS * comb(31, i)) for i in range(32)
    ]
    assert max(regular) == regular[0] == 1
    special = [
        F(126 * comb(126, i) * head_count(i, True), 31 * MASS * comb(30, i))
        for i in range(31)
    ]
    assert all(a <= b for a, b in pairwise(special))
    tilted = (
        sum(p * comb(30, i) * CEILING**i for i, p in enumerate(special))
        / (1 + CEILING) ** 30
    )
    assert tilted <= RATE
    print(
        "colex",
        len(PARTS),
        "regular max",
        max(regular),
        "last at",
        CEILING,
        "millionths",
        ceil(tilted * 10**6),
    )
