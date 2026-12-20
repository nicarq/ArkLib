from collections import Counter
from functools import lru_cache
from itertools import product

from rankone import ALL, ENDS, INTERIORS, ROWS, layout, pack, subsets

EMPTY = frozenset()
SIX = (
    (27, 2, 3, 46),
    (28, 0, 6, 49),
    (28, 0, 11, 54),
    (28, 1, 14, 57),
    (28, 2, 14, 57),
    (28, 3, 11, 54),
)


def bases(data, p, o, rank, moving):
    anchors = set()
    missing = set()
    for base in subsets(INTERIORS, rank):
        phase = tuple(int(i not in base) for i in ROWS)
        caps = tuple(256 if i in base else p + rank for i in ROWS)
        if pack(data, o, phase, caps) < p:
            continue
        if moving:
            possible = {
                i
                for i in base
                if pack(data, o, phase, caps, ALL, i, p + rank - 56) >= p
            }
            if not possible:
                continue
            anchors.update(possible)
        missing.update(INTERIORS - base)
    return missing if not moving or len(anchors) >= 2 else set()


def all_interiors():
    counts = Counter()
    for block, band in product(range(23, 29), range(4)):
        data = layout(ALL, block, band)
        for o in range((9 * 64 + 17 - 11 * 49) // 2 + 1):
            for p in range(49 + o, pack(data, o, [0] * 9, [256] * 9) + 1):
                assert p < 52 + o
                phase = tuple(int(i in ENDS) for i in ROWS)
                caps = tuple(p + 7 if i in ENDS else 256 for i in ROWS)
                if pack(data, o, phase, caps) < p:
                    continue
                counts["after endpoints"] += 1
                for rank in range(2, 7):
                    for moving in (False, True):
                        if not moving and p < o + 56 - rank:
                            continue
                        missing = bases(data, p, o, rank, moving)
                        if not missing:
                            continue
                        assert rank == 6 and missing <= {2, 5, 6}
                        assert block == 28 and (
                            (band in (0, 3) and p == 66 and o in (16, 17))
                            or (moving and band == 0 and (o, p) in ((6, 55), (8, 57)))
                        )
                        counts["surviving" if moving else "frozen"] += 1
                        for deleted, ordinary in product(missing, (3, 4, 7)):
                            base = INTERIORS - {deleted}
                            phase = tuple(int(i not in base) for i in ROWS)
                            caps = tuple(
                                p + 1 if i == ordinary else 256 if i in base else p + 6
                                for i in ROWS
                            )
                            assert pack(data, o, phase, caps) < p
    print("full interior projection", dict(counts), flush=True)


def equality():
    attempts = 0
    for block, band, o, p in SIX:
        data = layout(ALL, block, band)
        for D in subsets(INTERIORS, 3):
            C = INTERIORS - D
            phase = tuple(int(i in ENDS) for i in ROWS)
            caps = tuple(p if i in D else p + 5 if i in ENDS else 256 for i in ROWS)
            if pack(data, o, phase, caps) < p:
                continue
            for u, f in product((0, 1), range(2, 5)):
                if f + u >= 5:
                    continue
                attempts += 1
                possible = set()
                for A in subsets(C, f):
                    phase = tuple(
                        1 if i in C - A else 2 if i in ENDS else 0 for i in ROWS
                    )
                    caps = tuple(
                        p
                        if i in D
                        else p + f
                        if i in C - A
                        else p + 5
                        if i in ENDS
                        else 256
                        for i in ROWS
                    )
                    for i in A:
                        if pack(data, o, phase, caps, ALL, i, p + f + u - 48) >= p:
                            possible.add(i)
                assert len(possible) < 2
    print("six equality layouts", attempts, "extra profiles", flush=True)


def capacity(data, o, p, f, c):
    end = p + 1 + 4 * c
    q = p + f - 48 - 4 * c

    @lru_cache(None)
    def fits(
        low=EMPTY,
        after=EMPTY,
        cap=256,
        late=EMPTY,
        cap2=256,
        fixed=None,
        anchor=None,
        stationary=EMPTY,
    ):
        phase = tuple(
            3 if i in ENDS else 1 if i in after else 2 if i in late else 0 for i in ROWS
        )
        caps = tuple(
            end
            if i in ENDS
            else cap
            if i in after
            else cap2
            if i in late
            else p
            if i == fixed
            else p + 1
            if i in low
            else 256
            for i in ROWS
        )
        return pack(data, o, phase, caps, ALL, anchor, q, stationary) >= p

    return fits


def fixed(fits, p, f, g, c, delta, key, counts):
    for k in INTERIORS:
        if not fits(fixed=k):
            continue
        G = INTERIORS - {k}
        frozen = []
        budget = min(g, delta + g - 5)
        for A in subsets(G, g):
            if not fits(after=G - A, cap=p + g, fixed=k):
                continue
            if any(
                fits(EMPTY, A - B, p + g + 8 - 4 * c, G - A, p + g, fixed=k)
                for B in subsets(A, budget)
            ):
                frozen.append(A)
        if not frozen:
            continue
        moving = []
        possible = set()
        for A in subsets(G, f):
            good = {i for i in A if fits(after=G - A, cap=p + f, fixed=k, anchor=i)}
            if good:
                possible.update(good)
                moving.append(A)
        if len(possible) < 2:
            continue
        assert c == 0
        counts["fixed initial"] += 1
        chosen = frozen if g == 5 else moving
        support = set().union(*(G - A for A in chosen))
        for size in range(1, len(support) + 1):
            for circuit in subsets(support, size):
                R = G - circuit
                for marks in (EMPTY, *subsets(G, 1), *subsets(G, 2)):
                    low = R - marks
                    if size >= 5 and len(circuit - marks) >= 4:
                        low |= circuit - marks
                    if not fits(low, fixed=k):
                        continue
                    if len(marks) == 2 and any(
                        not fits(low, frozenset({i}), p + 8, fixed=k) for i in marks & R
                    ):
                        continue
                    assert size == 4 and marks == R and delta == 2 and g == 5
                    assert all(not fits(frozenset({i}), fixed=k) for i in R)
                    counts["fixed last", f] += 1
                    if f == 5:
                        continue
                    assert f == 4 and key == (28, 0, 6, 51) and k == 2 and R == {1, 4}
                    assert all(7 in A for A in moving) and not fits(
                        frozenset({7}), fixed=k
                    )


def varying(fits, p, f, c, key, counts):
    @lru_cache(None)
    def frozen(held, low):
        return fits(low, INTERIORS - held, p + 5)

    @lru_cache(None)
    def moving(base, low):
        return frozenset(
            i for i in base if fits(low, INTERIORS - base - low, p + f, anchor=i)
        )

    def possible_pair(base, pair):
        return bool(base & pair) and all(
            fits(
                after=INTERIORS - base, cap=p + f, anchor=i, stationary=INTERIORS - pair
            )
            for i in base & pair
        )

    allowed = set().union(*(moving(A, EMPTY) for A in subsets(INTERIORS, f)))
    if len(allowed) < 2:
        return
    counts["smaller moving rank"] += 1
    lows = [EMPTY]
    for i in INTERIORS:
        lows.extend([s | {i} for s in lows if fits(s | {i})])
    for low in lows:
        if len(low) != 2:
            continue
        if not any(frozen(A | low, low) for A in subsets(INTERIORS, 5)):
            continue
        choices = [
            A
            for A in subsets(INTERIORS - low, f)
            if len(moving(A, low)) >= max(1, 2 - len(INTERIORS - low - A))
        ]
        if not choices or len(set().union(*(moving(A, low) for A in choices))) < 2:
            continue
        if len(choices) > 2:
            for pair in subsets(INTERIORS - low, 2):
                assert not any(possible_pair(B, pair) for B in choices)
            counts["inactive second test"] += 1
            choices = [
                A
                for A in choices
                if len(moving(A, low)) >= max(1, 3 - len(INTERIORS - low - A))
            ]
            if not choices or len(set().union(*(moving(A, low) for A in choices))) < 3:
                continue
        assert c == 0 and f == 4 and len(choices) <= 2
        common = set.intersection(*map(set, choices))
        assert len(common) >= 3
        for i in common:
            assert not any(moving(A, low | {i}) for A in choices)
        counts["inactive pairs"] += 1
    for low in lows:
        pure = {i for i in INTERIORS - low if fits(low, frozenset({i}), p + 8)}
        for d in (3, 4):
            if len(low) < 7 - d - 2 - c:
                continue
            for D in subsets(INTERIORS, d):
                if len(D & low) > 4 - d:
                    continue
                R = INTERIORS - D
                marked = R - low
                if len(marked) > 2 + c or len(marked) == 2 + c and not marked <= pure:
                    continue
                needed = 4 if d == 4 else 2 if low & D else 3
                if (
                    sum(frozen((INTERIORS - J) | low, low) for J in subsets(D, 2))
                    < needed
                ):
                    continue
                if f > 8 - d or (not c and f == 8 - d and marked):
                    continue
                for A in subsets(R, f - 1):
                    if not all(moving(A | {i}, low) for i in D - low):
                        continue
                    forbidden = set().union(
                        *((A | {i}) - moving(A | {i}, low) for i in D - low)
                    )
                    if forbidden & (D - low):
                        forbidden.update(D - low)
                    if len(INTERIORS - forbidden) < 2:
                        counts["incompatible anchors"] += 1
                        continue
                    if len(INTERIORS - forbidden) == 2:
                        assert not all(
                            possible_pair(A | {i}, INTERIORS - forbidden)
                            for i in D - low
                        )
                        counts["two remaining anchors"] += 1
                        continue
                    counts["common coloops"] += 1
                    assert c == 1 and len(marked) == 3 and f == 8 - d
                    print("common coloops", key, "support", sorted(D), flush=True)


def last():
    counts = Counter()
    for block, band in product(range(23, 29), range(4)):
        data = layout(ALL, block, band)
        for o in range((9 * 64 + 17 - 11 * 43) // 2 + 1):
            for p in range(43 + o, pack(data, o, [0] * 9, [256] * 9) + 1):
                key = block, band, o, p
                for f, g, c in product(range(2, 6), range(2, 6), (0, 1)):
                    if max(f, g) < 5:
                        continue
                    delta = p - o - 43 - 4 * c
                    if delta + g < 5 or p + f < 49 + 4 * c:
                        continue
                    fits = capacity(data, o, p, f, c)
                    if not fits():
                        continue
                    counts["initial"] += 1
                    fixed(fits, p, f, g, c, delta, key, counts)
                    if f < 5 - delta:
                        varying(fits, p, f, c, key, counts)
    print("extra six-interior projection tests", dict(counts), flush=True)


if __name__ == "__main__":
    all_interiors()
    equality()
    last()
