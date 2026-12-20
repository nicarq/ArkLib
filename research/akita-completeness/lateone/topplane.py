from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product

from twosigns import first, fragments, passes, remaining, subsets

Q = 2**32 - 99


def contains_top(slot):
    return any((8 * slot + index) % 11 == 10 for index in range(8))


@cache
def loss(block, i, j):
    origin = 256 * (8 * block - 124) - 16768

    def usable(column):
        a = origin + 256 * i + column
        b = origin + 256 * j + column
        return not contains_top(a) and contains_top(b)

    return sum(not any(usable(c) for c in part) for part in fragments(block, i))


def feasible(block, moving, p, q):
    if not passes(block, p, q, moving, True, Counter()):
        return False
    for i in moving:
        rank = p - remaining(block, frozenset({i}), moving, q, True)
        for j in moving - {i}:
            both = p - remaining(block, frozenset({i, j}), moving, q, True)
            if rank > 2 * (q - 1) + loss(block, i, j):
                return False
            if both > 2 * (q - 1) + loss(block, i, j) + loss(block, j, i):
                return False
    return True


def arithmetic():
    origin = 4 * (8**11 - 1) // 7
    assert (origin - Q // 2) // 8**10 == 2
    assert (origin + Q // 2) // 8**10 == 6
    assert 4 * 8**10 == Q + 99
    assert 2 * 7**2 < Q
    for block, i, j in product(range(24, 29), range(1, 8), range(1, 8)):
        if i != j:
            assert loss(block, i, j) <= 2
    trial = (40 * Fraction(2**29, Q) ** 2) ** 256
    assert trial < Fraction(1, 2**173)
    count = 6 * 6 * 512 * 42 * 4 * 2048 * Q
    assert Fraction(251, 250) * count * trial < Fraction(1, 2**109)
    print("top-plane test cost after selection below 2^-109")


def scan():
    for gain in (7, 10, 11, 12):
        records = Counter()
        for block, p in product(range(24, 29), range(gain + 1, 37)):
            q = p - gain
            allowed = first(block, p, q)
            for size in range(3, len(allowed) + 1):
                for moving in subsets(allowed, size):
                    if feasible(block, moving, p, q):
                        records[size, p] += 1
        print("loss at least", gain, "profiles", sum(records.values()))
        for size in range(3, 8):
            ranks = sorted(p for n, p in records if n == size)
            if not ranks:
                continue
            print("moving", size, "possible ranks", ranks)
            assert gain < 12 and ranks[0] >= 14
            if gain == 10:
                assert size >= 6
            if gain == 11:
                assert size == 7


if __name__ == "__main__":
    arithmetic()
    scan()
