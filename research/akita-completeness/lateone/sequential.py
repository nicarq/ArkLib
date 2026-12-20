from collections import Counter
from itertools import pairwise, product

from rankone import ROWS


def raw_path(block, i, j):
    a = 256 * (8 * block + i - 124) - 16768
    b = 256 * (8 * block + j - 124) - 16768
    count = Counter(((a + k) // 11, (b + k) // 11) for k in range(256))
    edges = list(count)
    for k, (left, right) in enumerate(pairwise(edges)):
        assert sum(a != b for a, b in zip(left, right)) == 1
        if k:
            assert all(a != b for a, b in zip(edges[k - 1], right))
    d = min(3 * (i - j) % 11, 3 * (j - i) % 11)
    assert set(list(count.values())[1:-1]) == {d, 11 - d}
    return d, tuple(count.values())


def physical():
    count = Counter()
    for b, i, j in product(range(23, 29), ROWS, ROWS):
        if i == j:
            continue
        d, widths = raw_path(b, i, j)
        count[d] += 1
        assert sum(widths) == 256
        for cutoff in range(1, d + 1):
            short = sum(w < cutoff for w in widths)
            assert short == int(widths[0] < cutoff) + int(widths[-1] < cutoff)
    print("ordered physical paths by smaller width", sorted(count.items()))


def extend(space, x):
    return space | {v ^ x for v in space}


def walk(values, widths, start, paired):
    first = start + int(paired)
    space = {0, values[start]}
    cost = 0
    if paired:
        if not values[start] or values[first] in space:
            return 0
        space = extend(space, values[first])
        cost = widths[start]
    for k in range(start - 1, -1, -1):
        if values[k] not in space:
            cost += widths[k]
            space = extend(space, values[k])
    for k in range(first + 1, len(values)):
        if values[k] not in space:
            cost += widths[k - 1]
            space = extend(space, values[k])
    return cost


def rank(values):
    space = {0}
    for x in values:
        space = extend(space, x)
    return len(space).bit_length() - 1


def finite():
    count = Counter()
    witnesses = Counter()
    for widths in ((1, 2, 3, 1), (2, 3, 2, 1), (1, 3, 4, 1), (3, 1, 2, 3)):
        d = min(widths[1:-1])
        for values in product(range(8), repeat=len(widths) + 1):
            r = rank(values)
            single = max(
                walk(v, w, k, False)
                for k in range(len(values))
                for v, w in ((values, widths), (values[::-1], widths[::-1]))
            )
            double = max(walk(values, widths, k, True) for k in range(len(widths)))
            a = max(single, double)
            if double > r:
                witnesses["excluded by two-label start"] += 1
                assert single > r
            if a > r:
                count["excluded"] += 1
                continue
            count["allowed"] += 1
            assert a >= r - 1
            if 0 in values:
                assert a == r
            for width, x, y in zip(widths, values, values[1:]):
                if width >= 2:
                    assert bool(x) == bool(y)
                if width >= 3:
                    assert x == y
            if d >= 2:
                inside = values[1:-1]
                assert all(inside) or not any(inside)
                assert rank(inside) <= (1 if 0 in values or d >= 3 else 2)
                if 0 in values and all(inside):
                    witnesses["zero only at short end"] += 1
    assert min(witnesses.values()) > 0 and len(witnesses) == 2
    print("binary vector paths", dict(count), "boundary checks", dict(witnesses))


if __name__ == "__main__":
    physical()
    finite()
