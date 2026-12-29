from collections import Counter
from fractions import Fraction as F
from itertools import combinations

from capacity import allowed
from pivot import relaxed
from sharpen import covered

assert __debug__


def compact(G, h):
    skip = covered(G) | {8}
    fixed = {1} if tuple(sorted(G)) == (1018, 1019) else set()
    for old in relaxed(G, h):
        charges = {b: set() if b in skip else bands for b, bands in old.items()}
        if h >= 4:
            yield {**charges, 29: fixed | (charges[29] & {h})}
        else:
            for j in sorted(set(range(h + 1)) - fixed):
                yield {**charges, 29: fixed | {j}}


def replay():
    q = 2**32 - 99
    for g in allowed(0):
        assert sum(1 for i in range(11) if (8 * i + 7) % 11 != 10) >= 2
    assert 128 * 2048 + 256 * 11 + 2048 * 11 <= 141 * 2048
    assert 128 * 2048 + 8 * 256 * 11 + 2048 * 11 >= 142 * 2048
    assert 15808 + 110 * 128 + 16 == 29 * 1024 + 13 * 16
    assert 2 * 64 + 13 == 141
    assert 3 * 184 % 64 == 40
    assert all(3 * c // 64 == 8 and 3 * c % 64 >= 2 for c in range(172, 185))
    assert all(3 * c // 64 == 8 and 3 * c % 64 >= 32 for c in (188, 189))
    assert F(2**29, q) ** 32 + F(11, q**4) + F(1, q**2) + F(1, q**128) + F(
        2**4352, 2**3328 * q**64
    ) * F(2**32, q) ** 256 < F(1, 2**63)
    for h in range(10):
        upper = Counter()
        for G in combinations(allowed(0), 2):
            for charges in compact(G, h):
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
