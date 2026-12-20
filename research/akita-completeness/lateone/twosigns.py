from bisect import bisect_right
from collections import Counter
from functools import cache
from itertools import accumulate, product

from rankone import ALL, ENDS, INTERIORS, ROWS, layout, pack, subsets, witnesses


@cache
def fragments(block, row):
    return tuple(
        frozenset(label[row]) for label in witnesses(ALL, block) if row in label
    )


@cache
def distances(i, j):
    return min(3 * (i - j) % 11, 3 * (j - i) % 11)


@cache
def pairs(block, i, j, start):
    left = fragments(block, i)
    right = fragments(block, j)
    d = distances(i, j)
    weights = []
    for k in range(start, len(right) - 1, 2):
        a, b = right[k : k + 2]
        (bridge,) = (v for v in left if v & a and v & b)
        low, high = sorted((len(a & bridge), len(b & bridge)))
        assert low <= d <= high
        weights.append(low)
    return tuple(accumulate(sorted(weights)))


def upper(block, i, j, q):
    n = len(fragments(block, j))
    prices = (pairs(block, i, j, start) for start in (0, 1))
    return min(n - len(c) + bisect_right(c, q) for c in prices)


@cache
def avoiding(block, held):
    return layout(ALL - held, block, 4)


@cache
def remaining(block, held, moving, q, duplicate):
    data = avoiding(block, held)
    if duplicate:
        cap = min(len(fragments(block, i)) for i in held) + 5
        caps = tuple(q if i in ENDS else cap if i in moving else 1 for i in ROWS)
    else:
        caps = tuple(q if i in ENDS | moving else q - 1 for i in ROWS)
    return pack(data, q, (0,) * 9, caps)


def first(block, p, q):
    return {
        i
        for i in INTERIORS
        if p - remaining(block, frozenset({i}), INTERIORS, q, False)
        <= len(fragments(block, i))
    }


def passes(block, p, q, moving, duplicate, counts):
    n = {i: len(fragments(block, i)) for i in moving}
    least = {
        i: p - remaining(block, frozenset({i}), moving, q, duplicate) for i in moving
    }
    if any(least[i] > n[i] for i in moving):
        return False
    counts["one anchor"] += 1
    for i in moving:
        price = min(q, n[i] + 5) if duplicate else q
        if any(least[j] > upper(block, i, j, price) for j in moving - {i}):
            return False
    counts["bridges"] += 1
    for i in moving:
        price = min(q, n[i] + 5) if duplicate else q
        for j in moving - {i}:
            d = distances(i, j)
            both = p - remaining(block, frozenset({i, j}), moving, q, duplicate)
            if duplicate and both > min(n[i], n[j]) + 4:
                return False
            missing = 11 * n[j] - 256
            if d * least[j] + (11 - d) * (both - n[i]) - missing > 2 * price:
                return False
    counts["alternating"] += 1
    return True


def scan():
    prefix = Counter()
    for p in range(8, 212):
        q = p - 7
        possible = first(23, p, q)
        if len(possible) < 3:
            continue
        assert possible == {5, 6, 7}
        lower = p - remaining(23, frozenset({5}), INTERIORS, q, False)
        assert lower > upper(23, 6, 5, q)
        prefix["anchor profiles"] += 1
    print("block 23", dict(prefix), flush=True)
    for duplicate, gain in ((False, 14), (True, 7)):
        counts = Counter()
        limits = {}
        for block, p in product(range(24, 29), range(gain + 1, 212)):
            q = p - gain
            possible = first(block, p, q)
            for size in range(3, len(possible) + 1):
                for moving in subsets(possible, size):
                    counts["tested"] += 1
                    if not passes(block, p, q, moving, duplicate, counts):
                        continue
                    assert duplicate and p <= 36
                    limits[size] = max(p, limits.get(size, 0))
        print(
            "gain",
            gain,
            dict(counts),
            "largest rank by moving count",
            limits,
            flush=True,
        )


if __name__ == "__main__":
    scan()
