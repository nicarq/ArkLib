from fractions import Fraction as F
from math import comb

from multipliers import FIELD, Q


def colex():
    assert comb(126, 31) < 2**98 < comb(127, 31) < comb(128, 31) < 2**99
    assert all(
        comb(127 - t, 31 - h) <= 2**h * comb(127 - t, 31)
        for t in range(41)
        for h in range(1, min(t, 31) + 1)
    )
    print(
        "last allowed index 126, maximum signed prefix counts checked through length 40"
    )


def distance():
    n = 43 * 112
    d = 2 * 126 - 1
    hidden = (127 - 112) * 43
    z = F(9, 100)
    reserve = F(3, 1 - z)
    assert reserve > 1 and 3 * z + 3 / reserve == 1 + 2 * z
    loss = 20 * 3**hidden * reserve**d * (1 + 2 * z) ** n / z**740 / 2 ** (129 * 43)
    assert loss * 2**367 < 1
    print(
        "entries, free parameters, unobserved signs, distance, failure exponent",
        n,
        d,
        hidden,
        740,
        367,
    )


def prefix(t):
    return min(1, F(comb(127 - t, 31), 2**98))


def matching():
    count = 43 - 2 * 10
    cutoff = 27
    assert count == 23 and 2 * (cutoff - 14) > 25
    bad = prefix(cutoff) ** (2 * count)
    for a in range(cutoff):
        b = 40 - max(0, a - 14)
        assert b >= a and max(a, 14) + b == 54
        bad += count * (prefix(a) * prefix(b)) ** (count - 1)
    total = comb(43, count) * bad
    assert total * 2**380 < 1
    print(
        "disjoint row pairs, unconstrained dimension loss per pair, failure exponent",
        11,
        53,
        380,
    )


def rank_sum():
    frequency = 4 * 126
    pivots = 2 * (2 * 126 - 53)
    exponent = 11 * 4
    active = 4 * 740
    deleted = 10 * 2 * (2047 + 511 + 2 * (255 + 127))
    assert (frequency, pivots, exponent, active, deleted) == (504, 398, 44, 2960, 66440)
    cost = (6100 * active - 61 * deleted) // 1000
    price = F(2 ** (128 * (frequency - pivots)), 2**cost) * (1 + F(1, 16)) ** pivots
    assert 3 * exponent == 128 + 4
    assert price * 2**380 < 1
    print(
        "sum dimension, independent coordinates, Holder exponent, remaining bits, sum exponent",
        frequency,
        pivots,
        exponent,
        cost,
        380,
    )


def substitution():
    d = 2047 + 511
    s = 2 * (1408 - 34) - 2048
    assert s == 700 and 4 * s - d == 242
    shared = F(2 * (Q + 1) * Q**8, 4 ** (4 * s - d))
    split = F(4 * Q**16, 4 ** (8 * s - d))
    step = F(Q**16, 4 ** (4 * s))
    fee = shared + split + 4 * 4**d * step**2 / (1 - step)
    assert fee * 2**190 < 1
    print("substitution failure exponent", 190)


def combine():
    assert F(6, FIELD) * 2**120 < 1
    assert F(1, (FIELD - 2) ** 3) * 2**383 < 1
    loss = F(1, Q**20) + sum(F(1, 2**e) for e in (383, 367, 380, 380))
    assert loss * 2**360 < 1
    print("conditional collision, fourth moment, absolute bias exponents", 383, 360, 90)


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    colex()
    distance()
    matching()
    rank_sum()
    substitution()
    combine()


if __name__ == "__main__":
    main()
