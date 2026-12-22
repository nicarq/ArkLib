from fractions import Fraction as F
from functools import cache
from math import ceil

from hinge import earlier
from mask_atoms import LIMIT, ROWS, prefixes, risk
from rowbounds import Q, upper_root
from weighted_list import rows

NATIVE = 4 * 1024
ORDINARY = 2047 + 9 * 511
SHARED = NATIVE + ORDINARY
MAXIMUM = SHARED + 255
SCALE = 10**12
CONFIG = ((22, 9, 1), (26, 7, 2), (26, 6, 1))


@cache
def common():
    labels = ROWS * sum((t + 1) * (t - g) for t, g, _ in CONFIG)
    masks = ROWS * (prefixes(22)[1] + prefixes(26)[1])
    return earlier * (F(labels, 2**50) + F(masks, LIMIT) + 4 * risk(*CONFIG[0]))


@cache
def bias():
    total = sum(risk(*entry) for entry in CONFIG[1:]) + F(1, 2**399)
    return upper_root(total, 2, SCALE)


def margin(p):
    d = MAXIMUM - p
    u = ceil(F(10 * 1696 - d, 11))
    r = ceil(F(8 * 1632 - d, 8))
    j = max(u, ceil(F(7 * 1632 + 6 * u - d, 7)))
    assert 0 < u <= j <= 4094 and 0 < r <= 2047
    assert 11 * (u - 1) + d < 10 * 1696
    assert 8 * (r - 1) + d < 8 * 1632
    assert j == u or 7 * (j - u - 1) + d + u < 7 * 1632
    return 31999 * r - F(8 * 4955, 9) * (p + r + 2047 - j)


def main():
    rows()
    assert SHARED == 10742 and MAXIMUM == 10997
    assert Q**1000 > 2**31999 and 31**1000 < 2**4955 and 31**1000 > 16**1000 * 2**954
    assert F(2**32, Q) ** 2047 < 2 and 9 * 954 >= 4955
    m, where = min((margin(p), p) for p in range(MAXIMUM + 1))
    assert m > 400000
    print("widths, least margin in millibits, width", MAXIMUM + 1, m, where)
    for entry in CONFIG:
        print(*entry, ceil(2**80 * risk(*entry)))
    print("selected loss in trillionths", ceil(SCALE * common()))
    print("conditional character bias in trillionths", ceil(SCALE * bias()))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
