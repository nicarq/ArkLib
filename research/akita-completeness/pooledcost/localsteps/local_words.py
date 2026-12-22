from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import prod

Q = 2**32 - 99
GAIN = 335


def digit(t):
    return (t + 4) % 8 - 4


@cache
def derivative(steps):
    row = tuple(digit(t) for t in range(8))
    for h in steps:
        row = tuple(row[(j + h) % 8] - x for j, x in enumerate(row))
    return row


def untranslated():
    counts = Counter(v for h in product(range(8), repeat=4) for v in derivative(h))
    assert sum(counts.values()) == 8**5
    assert max(counts.values()) == counts[0] == 19192
    print("untranslated digit", sorted(counts.items()))
    return F(counts[0], 8**5)


def upper():
    counts = [0, 0]
    total = 0
    for shifts in product(range(-7, 8), repeat=4):
        w = prod(8 - abs(i) for i in shifts)
        left = -16 - sum(min(i, 0) for i in shifts)
        right = 16 - sum(max(i, 0) for i in shifts)
        assert 0 < right - left <= 32
        row = derivative(tuple(v % 8 for v in shifts))
        total += w * 32
        for c in range(2):
            counts[c] += w * sum(row[(t + c) % 8] != 0 for t in range(left, right))
    assert total == 32 * 8**8
    assert counts == [139037696, 139069440]
    print("upper digit differing counts for both carries, denominator", *counts, total)
    return 1 - F(min(counts), total) + F(198, 2**32)


def error(k):
    s = 8**k
    boundary = F(4 * (s * s - 1), 3 * s * Q)
    return F(99, 2**32) + boundary


def main():
    a = untranslated()
    costs = [max(upper(), a + error(9))]
    for rank in range(2, 11):
        k = 9 if rank < 6 else 8
        costs.append(a ** (k + rank - 10) + error(k))
    for rank, p in enumerate(costs, 1):
        assert 0 < p < 1
        bits = GAIN * rank
        assert p**1000 * 2**bits < 1
        print(
            "rank, probability upper billionths, millibits",
            rank,
            -(-p * 10**9 // 1),
            bits,
        )
    assert costs[1] ** 1000 * 2**674 > 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
