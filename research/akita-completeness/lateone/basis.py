from collections import Counter

from rankone import ALL, ENDS, INTERIORS, ROWS, layout, missing, pack, subsets


def profiles(gap):
    for block in range(23, 29):
        for band in range(4):
            data = layout(ALL, block, band)
            for o in range((9 * 64 + 17 - 11 * gap) // 2 + 1):
                p = o + gap
                if pack(data, o, [0] * 9, [64 + o] * 9) >= p:
                    yield data, o, p


def fixed_three(data, o, p, T, X):
    caps = [64 + o if i in X else p + 1 for i in ROWS]
    first = [int(i not in T) for i in ROWS]
    r = min(p, pack(data, o, first, caps, T))
    for j in INTERIORS - T:
        limit = r + (r + missing(data, j, T, o)) // 10
        if o + 1 < 8:
            limit = min(limit, 6 + (6 + missing(data, j, frozenset(), o)) // 10)
        caps[j] = min(p, limit)
    order = [int(i in ENDS) for i in ROWS]
    return pack(data, o, order, caps) >= p


def frozen_four(data, o, p, X):
    C = INTERIORS - X
    caps = [64 + o if i in X else p if i in C else p + 4 for i in ROWS]
    if pack(data, o, [int(i in ENDS) for i in ROWS], caps) < p:
        return False
    for x in X:
        moved = [p + 7 if i == x else caps[i] for i in ROWS]
        order = [2 if i in ENDS else int(i == x) for i in ROWS]
        if pack(data, o, order, moved) < p:
            return False
    for j in C:
        T = X | {j}
        order = [0 if i in T else 2 if i in ENDS else 1 for i in ROWS]
        k = min(p, pack(data, o, order, caps, T)) + 4
        first = list(caps)
        for i in C - T:
            first[i] = min(p + 1, k + (k + missing(data, i, T, o)) // 10)
        if pack(data, o, order, first) < p:
            return False
    return True


def moving_two(data, o, p, X, A, anchor, q):
    C = INTERIORS - X
    first = [int(i not in A | C) for i in ROWS]
    caps = [p if i in C else 64 + o if i in A else p + 2 for i in ROWS]
    return pack(data, o, first, caps, anchor=anchor, later=q)


def run():
    stats = Counter()
    for data, o, p in profiles(22):
        stats["three profiles"] += 1
        for T in subsets(INTERIORS, 3):
            for X in subsets(T, 2):
                stats["fixed triples"] += 1
                assert not fixed_three(data, o, p, T, X)
    print("rank three", dict(stats), "survivors 0", flush=True)
    assert stats["three profiles"] == 3170
    stats.clear()
    for data, o, p in profiles(32):
        stats["four profiles"] += 1
        if o < 3:
            continue
        for X in subsets(INTERIORS, 3):
            if not frozen_four(data, o, p, X):
                continue
            stats["marked triples"] += 1
            for A in subsets(X, 2):
                values = [moving_two(data, o, p, X, A, j, o - 2) for j in A]
                stats["basis pairs"] += 1
                stats["anchors reaching p"] += sum(n >= p for n in values)
                assert max(values) < p
    print("rank four", dict(stats), "survivors 0", flush=True)
    assert stats["four profiles"] == 2070


if __name__ == "__main__":
    run()
