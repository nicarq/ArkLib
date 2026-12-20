from collections import Counter
from itertools import product

from rankone import ENDS, INTERIORS, ROWS, layout, local_cap, pack, profiles, subsets


def fits(data, case, basis, whole, outside):
    p = case.p
    stage = tuple(
        0 if j in basis else 1 if j in whole else 2 if j in INTERIORS else 3
        for j in ROWS
    )
    caps = [256 if j in basis else p + case.f if j in whole else 256 for j in ROWS]
    rank = min(p, pack(data, outside, stage, caps, whole))
    for j in INTERIORS - whole:
        caps[j] = min(p + case.f, local_cap(data, j, whole, outside, rank))
    caps[0] = caps[8] = case.endpoint
    return pack(data, outside, stage, caps) >= p


def first(data, case, basis, outside):
    stage = tuple(0 if j in basis else 1 if j in INTERIORS else 2 for j in ROWS)
    caps = tuple(
        256 if j in basis else case.p + case.f if j in INTERIORS else case.endpoint
        for j in ROWS
    )
    return pack(data, outside, stage, caps) >= case.p


def possible(data, case, counts, needed):
    inside = data.rows & INTERIORS
    p = case.p
    union = set()
    for size in range(max(case.f, case.g), len(inside) + 1):
        rank = 8 * size + 4 * case.U
        outside = p - rank + case.g + case.v
        if p + case.f + case.u - 1 < rank or outside < 0:
            break
        cap = 8 * len(inside) + 4 * len(data.rows & ENDS) + outside
        if 11 * p > len(data.rows) * cap + 17:
            break
        for basis in subsets(inside, case.f):
            if basis <= union or not first(data, case, basis, outside):
                continue
            counts["base"] += 1
            for extra in subsets(inside - basis, size - case.f):
                if fits(data, case, basis, basis | extra, outside):
                    union.update(basis)
                    break
            if len(union) >= needed:
                return True
    return False


def scan(two=False):
    for n in range(3, 8):
        counts = Counter()
        for e in range(3):
            if two and e != 2:
                continue
            h = n - e
            if h < (2 if two else 3):
                continue
            cases = tuple(profiles(h, e, 2, 7))
            if not cases:
                continue
            for mid, ends in product(subsets(INTERIORS, h), subsets(ENDS, e)):
                for block, band in product(range(23, 29), range(4)):
                    data = layout(mid | ends, block, band)
                    for case in cases:
                        counts["tried"] += 1
                        if not possible(data, case, counts, 2 if two else 3):
                            continue
                        if two:
                            assert n == 7 and block >= 24 and case.outside <= 3
                            if case.outside == 3:
                                assert (block, band, mid) == (
                                    27,
                                    0,
                                    frozenset(range(1, 6)),
                                )
                        else:
                            assert n == 7 and block >= 24 and case.outside <= 2
                        counts["exterior", case.outside] += 1
        print("live", n, dict(counts), flush=True)


if __name__ == "__main__":
    scan()
    print("Two moving interiors with two moving endpoints")
    scan(True)
