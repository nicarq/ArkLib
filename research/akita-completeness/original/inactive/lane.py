from collections import Counter
from fractions import Fraction as F
from itertools import combinations

from capacity import allowed
from compact import compact

assert __debug__


def lane(G, h):
    for C in compact(G, h):
        if C[6] and (C[9] or C[15]):
            yield {**C, 6: set()}
            yield {**C, 9: set(), 15: set()}
        else:
            yield C


def replay():
    assert F(2**30, 2**32 - 99) ** 32 < F(1, 2**63)
    assert (128 * 2048 + 256 * 11 + 2048 * 10) == 139 * 2048 + 768
    assert 32 * (64 - 41 + 1) <= 1280
    for h in range(10):
        upper = Counter()
        for G in combinations(allowed(0), 2):
            for charges in lane(G, h):
                counts = Counter(
                    (30 + 10 * b + i) % 64
                    for b, bands in charges.items()
                    for i in bands
                )
                unpaid = [counts[j] + (j in charges) for j in range(64)]
                v = [sum(counts.values())] + [
                    sum(x >= n for x in unpaid) for n in range(1, 5)
                ]
                for j, x in enumerate(v):
                    upper[j] = max(upper[j], x)
        print(h, *upper.values())


if __name__ == "__main__":
    replay()
