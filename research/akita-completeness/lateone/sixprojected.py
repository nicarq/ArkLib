from collections import Counter
from functools import lru_cache

from multibasis import EMPTY, geometry, nine, restricted
from rankone import ENDS, INTERIORS, ROWS, pack, subsets


def budgets(block, band, o, p, f, c):
    q = p + f - 48 - 4 * c
    assert q >= 2

    @lru_cache(None)
    def fits(
        low=EMPTY, after=EMPTY, cap=256, anchors=EMPTY, stationary=EMPTY, inactive=EMPTY
    ):
        data = (
            restricted(block, band, o, q, anchors, stationary | inactive)
            if anchors
            else geometry(block, band)
        )
        stage = [2 if i in ENDS else int(i in after) for i in ROWS]
        caps = [
            p + 1 + 4 * c
            if i in ENDS
            else cap
            if i in after
            else p
            if i in inactive
            else p + 1
            if i in low
            else 256
            for i in ROWS
        ]
        return pack(data, o, stage, caps) >= p

    return fits


def inactive_pairs(fits, p, f, c, count):
    for W in subsets(INTERIORS, 2):
        if not fits(inactive=W):
            continue
        if not any(
            fits(after=INTERIORS - A - W, cap=p + 5, inactive=W)
            for A in subsets(INTERIORS, 5)
        ):
            continue
        possible = {}
        active = set()
        for A in subsets(INTERIORS - W, f):
            for S in subsets(A, 2):
                if fits(after=INTERIORS - A - W, cap=p + f, anchors=S, inactive=W):
                    possible.setdefault(A, set()).add(S)
                    active.update(S)
        if len(active) < 3:
            continue
        assert c == 0 and f == 4 and len(possible) <= 2
        core = frozenset.intersection(*possible)
        assert len(core) >= 3
        for i in core:
            assert not any(
                fits(frozenset({i}), INTERIORS - A - W, p + f, S, inactive=W)
                for A, anchors in possible.items()
                for S in anchors
            )
        count["two inactive", len(possible)] += 1


def supports(fits, p, f, c, count):
    valid = {}
    for A in subsets(INTERIORS, f):
        possible = {S for S in subsets(A, 2) if fits(EMPTY, INTERIORS - A, p + f, S)}
        if possible:
            valid[A] = possible
    if not valid:
        return
    anchors = set().union(*valid.values())
    if len(frozenset.union(*anchors)) < 3 or frozenset.intersection(*anchors):
        return
    count["eligible profiles"] += 1
    lows = [EMPTY]
    for i in INTERIORS:
        lows.extend([Z | {i} for Z in lows if fits(Z | {i})])

    @lru_cache(None)
    def possible(A, low, stationary=EMPTY):
        return frozenset(
            S
            for S in valid.get(A, ())
            if S.isdisjoint(stationary)
            and fits(low, INTERIORS - A - low, p + f, S, stationary)
        )

    for low in lows:
        pure = {i for i in INTERIORS - low if fits(low, frozenset({i}), p + 8)}
        for d in (3, 4):
            if len(low) < 7 - d - 2 - c or f > 8 - d:
                continue
            for D in subsets(INTERIORS, d):
                if len(D & low) > 4 - d:
                    continue
                R = INTERIORS - D
                marks = R - low
                if len(marks) > 2 + c or len(marks) == 2 + c and not marks <= pure:
                    continue
                needed = 4 if d == 4 else 2 if low & D else 3
                if sum(fits(low, T - low, p + 5) for T in subsets(D, 2)) < needed:
                    continue
                if not c and f == 8 - d and marks:
                    continue
                J = D - low
                partners = set()
                for A in subsets(R, f - 1):
                    if not all(possible(A | {j}, low) for j in J):
                        continue
                    remaining = frozenset.intersection(
                        *(possible(A | {j}, low, J) for j in J)
                    )
                    assert not remaining
                    partners.update(
                        i
                        for i in A
                        if all(frozenset((i, j)) in possible(A | {j}, low) for j in J)
                    )
                if not partners:
                    continue
                count["partners", len(partners)] += 1
                if len(partners) < 2:
                    continue
                assert c == 1 and f == 8 - d and len(marks) == 3
                yield D, marks


def run():
    count = Counter()
    for key in nine(43):
        _, _, o, p = key
        for c in (0, 1):
            delta = p - o - 43 - 4 * c
            if delta < 0:
                continue
            for f in range(2, 5 - delta):
                if p + f < 50 + 4 * c:
                    continue
                fits = budgets(*key, f, c)
                if not fits():
                    continue
                count["profiles"] += 1
                inactive_pairs(fits, p, f, c, count)
                for D, marks in supports(fits, p, f, c, count):
                    count["common"] += 1
                    print(
                        "three common coloops",
                        key,
                        "D",
                        sorted(D),
                        "marks",
                        sorted(marks),
                    )
    assert count["common"] == 2
    print("six projected", dict(count))


if __name__ == "__main__":
    run()
