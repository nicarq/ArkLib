from bisect import bisect_right
from collections import Counter
from dataclasses import replace
from functools import lru_cache
from itertools import product

from basis import frozen_four, profiles
from nearfull import SIX, capacity, fixed
from rankone import ALL, ENDS, INTERIORS, ROWS, layout, pack, subsets

EMPTY = frozenset()


@lru_cache(maxsize=32)
def geometry(block, band):
    return layout(ALL, block, band)


@lru_cache(maxsize=4096)
def restricted(block, band, o, q, anchors, stationary=EMPTY):
    data = geometry(block, band)
    assert anchors.isdisjoint(stationary)
    assert q >= len(anchors)
    if not stationary and o <= q:
        return data
    result = []
    for i, options in enumerate(data.options):
        row = []
        for left, x, right, y, prices in options:
            limit = o
            if i in stationary:
                limit = min(limit, q - len(anchors))
            if i not in anchors:
                exempt = x * (i - 1 in anchors) + y * (i + 1 in anchors)
                limit = min(limit, q + exempt)
            kept = tuple(
                (cut, costs[: bisect_right(costs, limit)])
                for cut, costs in prices
                if costs[0] <= limit
            )
            if kept:
                row.append((left, x, right, y, kept))
        result.append(tuple(row))
    return replace(data, options=tuple(result))


def nine(gap):
    for block, band in product(range(23, 29), range(4)):
        data = geometry(block, band)
        for o in range((9 * 64 + 17 - 11 * gap) // 2 + 1):
            top = pack(data, o, [0] * 9, [256] * 9)
            for p in range(gap + o, top + 1):
                yield block, band, o, p


def whole(data, o, p, basis, ordinary=None):
    stage = [int(i not in basis) for i in ROWS]
    caps = [
        p + 1 if i == ordinary else 256 if i in basis else p + len(basis) for i in ROWS
    ]
    return pack(data, o, stage, caps) >= p


def full_projection():
    count = Counter()
    for block, band, o, p in nine(49):
        assert p < 52 + o
        if not whole(geometry(block, band), o, p, INTERIORS):
            continue
        count["layouts"] += 1
        for rank, s in product(range(2, 7), (0, 2, 3)):
            q = p + rank - 56
            if q < (s or o) or rank < s:
                continue
            pairs = []
            for basis in subsets(INTERIORS, rank):
                if not whole(geometry(block, band), o, p, basis):
                    continue
                for anchors in subsets(basis, s):
                    data = restricted(block, band, o, q, anchors)
                    if whole(data, o, p, basis):
                        pairs.append((basis, anchors, data))
            if not pairs:
                continue
            count["pairs", s] += 1
            active = set().union(*(S for A, S, data in pairs))
            if s and len(active) <= s:
                continue
            count["union", s] += 1
            forced = frozenset.intersection(*(A for A, S, data in pairs))
            high = {
                i
                for i in forced
                if not any(whole(data, o, p, A, i) for A, S, data in pairs)
            }
            assert len(high) >= 4
    assert count["layouts"] == 30
    for s in (0, 2, 3):
        print(
            "full post rank",
            s,
            "with bases",
            count["pairs", s],
            "after union",
            count["union", s],
            "at least four exceptional coloops",
        )


def equality():
    attempts = 0
    for block, band, o, p in SIX:
        data = geometry(block, band)
        for D in subsets(INTERIORS, 3):
            C = INTERIORS - D
            stage = [int(i in ENDS) for i in ROWS]
            caps = [p if i in D else p + 5 if i in ENDS else 256 for i in ROWS]
            if pack(data, o, stage, caps) < p:
                continue
            for u, f in product((0, 1), range(2, 5)):
                q = p + f + u - 48
                if f + u >= 5 or q < 2:
                    continue
                attempts += 1
                eligible = set()
                for A in subsets(C, f):
                    stage = [1 if i in C - A else 2 if i in ENDS else 0 for i in ROWS]
                    caps = [
                        p
                        if i in D
                        else p + f
                        if i in C - A
                        else p + 5
                        if i in ENDS
                        else 256
                        for i in ROWS
                    ]
                    for S in subsets(A, 2):
                        shaped = restricted(block, band, o, q, S, D)
                        if pack(shaped, o, stage, caps) >= p:
                            eligible.update(S)
                assert len(eligible) < 3
    print("six equalities", attempts, "extra trials, none with three possible anchors")


def fixed_interior():
    count = Counter()
    for key in nine(43):
        block, band, o, p = key
        data = geometry(block, band)
        for f, g, c in product(range(2, 6), range(2, 6), (0, 1)):
            delta = p - o - 43 - 4 * c
            if max(f, g) < 5 or delta + g < 5 or p + f < 50 + 4 * c:
                continue
            base = capacity(data, o, p, f, c)
            if not base():
                continue

            def ignore_anchor(*args, anchor=None, base=base, **kwargs):
                return base(*args, **kwargs)

            count["initial"] += 1
            fixed(ignore_anchor, p, f, g, c, delta, key, count)
    print("fixed interior", dict(count))


def last_rank_four():
    triples, tested = 0, 0
    for data, o, p in profiles(32):
        if o < 4:
            continue
        for X in subsets(INTERIORS, 3):
            if not frozen_four(data, o, p, X):
                continue
            triples += 1
            C = INTERIORS - X
            for A in subsets(X, 2):
                stage = [int(i not in A | C) for i in ROWS]
                caps = [p if i in C else 64 + o if i in A else p + 2 for i in ROWS]
                assert pack(data, o, stage, caps) < p
                tested += 1
    print("minimum rank four", triples, "triples", tested, "failed pairs")


if __name__ == "__main__":
    full_projection()
    equality()
    fixed_interior()
    last_rank_four()
