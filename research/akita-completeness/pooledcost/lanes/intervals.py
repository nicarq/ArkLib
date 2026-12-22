from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import ceil

from ledger import Q, groups, suffix


def layout(b):
    j, h = groups(b)
    first = (64 * b + 2) // 3
    whole = set(range(first, first + j))
    labels = 0
    starts = Counter()
    complete = Counter()
    for i in range(1024):
        start = 16768 + 11 * i
        slots = [(start + k) % 256 for k in range(11)]
        hit = [x for x in slots if (64 * b) // 3 <= x <= (64 * b + 63) // 3]
        if not hit:
            continue
        labels += 1
        retained = sorted(set(hit) & whole)
        if not retained:
            continue
        row = (start + slots.index(retained[0])) // 256
        s = start - 256 * row - first
        starts[s] += 1
        assert retained == [first + t for t in range(s, s + 11) if 0 <= t < j]
        n = len(retained)
        count = sum(
            all(slots[(11 * u + k) // 8] in whole for k in range(11)) for u in range(8)
        )
        assert count == 8 * n // 11
        assert count >= n - 3 and 11 * count >= 8 * n - 10
        complete[row] += count
    assert labels == 128 and starts == Counter({s: 4 for s in range(-10, j)})
    assert sum(complete.values()) == h == 32 * j - 40 and len(complete) == 44
    return j, h


def chains(m, n, width=11):
    return sum(min(width, m + n - 1 - 2 * i) for i in range(min(m, n)))


def rectangles():
    count = 0
    for width in range(1, 6):
        for m in range(1, 7):
            for slots in combinations(range(7), m):
                hits = sorted(
                    (
                        sum(s <= i < s + width for i in slots)
                        for s in range(1 - width, 7)
                    ),
                    reverse=True,
                )
                for n in range(1, len(hits) + 1):
                    assert sum(hits[:n]) <= chains(m, n, width)
                    count += 1
    print("small interval tests", count)


@cache
def parameters(b):
    return (*layout(b), *suffix().get(b, (0, 0)))


def bound(b, delta, single, z=None):
    j, h, a, d = parameters(b)
    assert 0 <= delta <= 8 and 8 * delta <= 128
    if single:
        cap, k, g = 112, 20, 128 * j - 1024 - 8 * delta - a
    else:
        cap, k, g = 224, 32, 256 * j - 2112 - 16 * delta - a
    if z is not None:
        cap = 128 if single else 256
        g = cap * j - a - (z // 16 if single else (z + 512) // 8)
    assert 0 < g <= cap * j and k <= cap
    q, r = divmod(g, cap)
    e = 2 * delta
    mass = 4 * ((cap - r) * chains(q, e) + r * chains(q + 1, e))
    restored = k * max(
        0, F(mass, cap) - 3 * 4 * e, (8 * F(mass, cap) - 10 * 4 * e) / 11
    )
    rank = ceil(44 * g - k * h - 20 * d - mass + restored)
    return g, cap, mass, rank, max(0, rank) * 7 // 352


def at_z(b, delta, single, z):
    j, h, a, d = parameters(b)
    if single:
        g = 128 * j - z // 16 - a
        k = 20
    else:
        g = 256 * j - (z + 512) // 8 - a
        k = 32
    return max(0, 44 * g - k * h - 20 * (1024 * delta + d)) * 7 // 352


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert next(i for i in range(1, 513) if pow(Q, i, 512) == 1) == 128
    rectangles()
    print("block, slots, complete groups, list costs, exponents for deficits 0 to 8")
    for b in range(12):
        print(b, *parameters(b))
        for single in (False, True):
            values = [bound(b, t, single)[-1] for t in range(9)]
            assert values == sorted(values, reverse=True)
            print("one" if single else "both", *values)
    worst = bound(6, 4, False)
    assert worst == (2944, 224, 71168, 4299, 85)
    print("critical block, deficit four, g, cap, mass, rank, exponent", 6, *worst)
    print(
        "third largest width at most",
        32768 // 3,
        "two-component bits",
        at_z(6, 4, False, 32768 // 3),
    )
    assert at_z(6, 4, False, 32768 // 3) >= 143


if __name__ == "__main__":
    main()
