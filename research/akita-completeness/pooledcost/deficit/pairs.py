from fractions import Fraction as F
from itertools import product
from math import ceil

from multipliers import Q

SIGMA = 983270775
PENALTY = F(63, 100) * 2**22


def maximum(step):
    ways = {0: 1, 1: 0}
    for j in range(10):
        t = (step >> 3 * j) & 7
        ways = {
            0: max(ways[i] * (8 - t - i) for i in range(2)),
            1: max(ways[i] * (t + i) for i in range(2)),
        }
    return max(ways.values())


def small():
    for n in range(3, 6):
        for delta in range(-(n**3), n**3):
            counts = {}
            for x in range(n**3):
                y = (x + delta) % (n**3)
                t = tuple((y // n**i) % n - (x // n**i) % n for i in range(3))
                counts[t] = counts.get(t, 0) + 1
            values = []
            for row in product(range(2), repeat=3):
                v = 1
                last = 0
                for j, c in enumerate(row):
                    h = (delta // n**j) % n + last
                    v *= h if c else n - h
                    last = c
                values.append(v)
            assert sorted(v for v in values if v) == sorted(counts.values())


def pair():
    assert SIGMA**2 % Q == Q - 1
    width = 8**10
    offset = 4 * (width - 1) // 7
    assert (-(Q // 2) + offset) // width == -2 and (Q // 2 + offset) // width == 2
    steps = [SIGMA, -SIGMA, Q - SIGMA, SIGMA - Q]
    counts = [maximum(t) for t in steps]
    carry = ceil(F(Q, 8)) + 1
    repeated = F(carry + 4 * max(counts), Q)
    rank11 = max(F(width, Q), (1 + repeated) / 2)
    gap = min(min(t * SIGMA % Q, -t * SIGMA % Q) for t in (1, 2, 3))
    assert 2 * gap > width
    rank12 = max(F(5 * 8**9, Q), F(width, 2 * Q))
    print("largest low-digit difference pattern counts", *counts)
    print(
        "rank 11 and 12 atom upper bounds in millionths",
        ceil(10**6 * rank11),
        ceil(10**6 * rank12),
    )
    for t in range(23):
        p = rank11 if t == 11 else rank12 if t == 12 else min(1, F(8 ** (22 - t), Q))
        assert p * 4**t <= PENALTY


def projected():
    directions = (Q**8 - 1) // (Q - 1)
    for d in range(4):
        for k in range(d // 2 + 1):
            groups = 4 * (d - 2 * k)
            s = 700 + d - 22 * k
            r = 4 * s - 2558
            assert 8 * s - 2558 > 2 * 400
            value = 2 * directions * PENALTY**groups * (F(1, 4**r) + F(Q + 1, 4**400))
            assert value * 2**21 < F(9, 10)
            print(
                "deficit, both missing, pairs, rank, common-direction ppb",
                d,
                k,
                groups,
                r,
                ceil(10**9 * value),
            )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    small()
    pair()
    projected()
