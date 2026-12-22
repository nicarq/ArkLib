from fractions import Fraction as F
from functools import cache
from math import ceil

from hinge import earlier
from live_labels import complete, position
from mask_atoms import LIMIT, ROWS, prefixes, risk
from rowbounds import Q, upper_root

SHARED = 3 * 1024 + 2047 + 9 * 511
MAXIMUM = SHARED + 255
LOW = ((1240, 27), (2740, 26), (4280, 25), (5800, 24), (MAXIMUM, 23))
HIGH = ((1200, 29), (2730, 28), (4260, 27), (5800, 26), (SHARED, 25))
TAPS = tuple(range(23, 30))
SCALE = 10**12
CONFIG = ((22, 9, 1), *((t, g, a) for t in TAPS for g, a in ((8, 2), (7, 1))))


def loss():
    labels = ROWS * sum((t + 1) * (t - g) for t, g, _ in CONFIG)
    masks = ROWS * sum(prefixes(t)[1] for t in (22, *TAPS))
    return earlier * (F(labels, 2**50) + F(masks, LIMIT) + 4 * risk(22, 9, 1))


@cache
def bias(t):
    total = risk(t, 8, 2) + risk(t, 7, 1) + F(1, 2**68)
    return upper_root(total, 2, SCALE)


def exponent(total, p, t):
    d = total - p
    first = ceil(F(10 * (2048 - 16 * 22) - d, 11))
    n = 2048 - 16 * t
    delta = ceil(F(9 * n - d, 9))
    joint = max(first, ceil(F(8 * n + 7 * first - d, 8)))
    assert 0 < first < joint <= 4094 and 0 < delta <= 2047
    assert 11 * (first - 1) + d < 10 * (2048 - 16 * 22)
    assert 9 * (delta - 1) + d < 9 * n
    assert 8 * (joint - first - 1) + d + first < 8 * n
    l = p + 4094 - joint
    assert 0 <= l <= 8 * 2047
    paid = max(0, l - 8 * (2047 - max(0, joint - delta)))
    return 31999 * delta - 4955 * l + 954 * paid


def rows():
    discard = set(range(32)) | {64 * a + j for a in range(4) for j in range(12, 22)}
    for a in range(4):
        band = {64 * a + j for j in range(12, 22)}
        assert len(set(range(32)) | band) == (32 if a == 0 else 42)
        assert not band.intersection(range(4))
    sets = [
        {
            i
            for i in complete(r, r + 1)
            if discard.isdisjoint(range(position(i)[1], position(i)[1] + 11))
        }
        for r in range(66, 109)
    ]
    least = min(map(len, sets))
    assert sum(map(len, sets)) == len(set.union(*sets))
    assert len(sets) - 23 // least >= ROWS
    print("rows, minimum eligible labels, required", len(sets), least, ROWS)


def main():
    rows()
    assert Q**1000 > 2**31999 and 31**1000 < 2**4955 and 31**1000 > 16**1000 * 2**954
    assert F(2**32, Q) ** 2047 < 2 and 31999 > 8 * 954
    assert sum(16 - abs(i) for i in range(-15, 16)) == 256
    assert SHARED == 9718 and MAXIMUM == 9973
    print(
        "cap, support count left, first risk, second risk in units of 2^-80, bias in trillionths"
    )
    for t in TAPS:
        print(
            t,
            prefixes(t)[1],
            ceil(2**80 * risk(t, 8, 2)),
            ceil(2**80 * risk(t, 7, 1)),
            ceil(bias(t) * SCALE),
        )
    print("sum cap, start, end, taps, minimum margin in millibits")
    for table in (LOW, HIGH):
        total = table[-1][0]
        start = 0
        for cap, t in table:
            margin = min(exponent(total, p, t) for p in range(start, cap + 1))
            print(total, start, cap, t, margin)
            assert margin >= 69000
            start = cap + 1
    print("selected exception in trillionths", ceil(loss() * SCALE))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
