from collections import Counter
from fractions import Fraction as F
from itertools import combinations

from capacity import allowed
from pivot import cases

assert __debug__


def covered(G):
    result = {7}
    for g in G:
        raw = {16768 + 11 * g + i - 109 * 256 for i in range(11)}
        for b in {3 * c // 64 for c in raw}:
            slots = {3 * c % 64 for c in raw if 3 * c // 64 == b and 3 * c % 64 >= 2}
            if len(slots) >= 4 or len(slots) >= 2 and max(slots) >= 32:
                result.add(b)
            else:
                assert (g, b) == (1022, 4)
    return result


def sharper(G, h):
    skip = covered(G)
    for charges in cases(G, h):
        yield {b: set() if b in skip else v for b, v in charges.items()}


def replay():
    q = 2**32 - 99
    assert F(2**32, q) ** 2048 < 2
    assert 2 * 5888 - (4096 + 6144 + 1024) == 512
    assert 4 * 5888 - (4096 + 6144 + 8192 + 3 * 1024) == 2048
    assert all(3 * c // 64 == 7 and 3 * c % 64 >= 2 for c in range(153, 171))
    assert 3 * 170 % 64 >= 32
    assert 18 * 256 - 4096 - 256 == 256
    assert F(6, 2**511) + F(1, 2**255) + F(1, 2**66) < F(1, 2**65)
    for h in range(10):
        upper = Counter()
        for G in combinations(allowed(0), 2):
            for charges in sharper(G, h):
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
