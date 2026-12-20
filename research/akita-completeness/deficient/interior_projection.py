from collections import Counter
from fractions import Fraction as F

from check import all_masks, columns, source

ALL = frozenset(range(9))
INSIDE = frozenset(range(1, 8))
ENDS = ALL - INSIDE


def packed(rows, block, band, o, groups, fixed_cap=None):
    labels = [a for a in source(block) if a.keys() <= rows]
    K = columns(rows, band)
    splits = [a for a in labels if len(a) > 1]
    assert len(splits) <= 8
    stage = {i: j for j, (part, _) in enumerate(groups) for i in part}
    assert stage.keys() == rows
    table = []
    for i in rows:
        cap = groups[stage[i]][1]
        if fixed_cap is not None and i in ENDS:
            cap = min(cap, fixed_cap)
        single = [a[i] for a in labels if len(a) == 1 and i in a]
        complete = sorted(len(t - K) for t in single if len(t) == 11)
        cut = [t for t in single if len(t) < 11]
        assert len(cut) <= 1
        touching = [
            (1 << j, a[i], min(stage[h] for h in a) == stage[i])
            for j, a in enumerate(splits)
            if i in a
        ]
        assert len(touching) <= 2
        best = {}
        for bits in range(1 << len(touching)):
            chosen = [t for j, t in enumerate(touching) if bits >> j & 1]
            key = sum(bit for bit, _, _ in chosen)
            top = -1000
            for outer in [set()] + cut:
                used = len(outer) + sum(len(s) for _, s, first in chosen if first)
                paid = len(outer - K) + sum(len(s - K) for _, s, _ in chosen)
                if used > cap or paid > o:
                    continue
                count = int(bool(outer))
                for cost in complete:
                    used += 11
                    paid += cost
                    if used > cap or paid > o:
                        break
                    count += 1
                top = max(top, count)
            best[key] = top
        table.append((sum(bit for bit, _, _ in touching), best))
    return max(
        m.bit_count() + sum(tab[m & tags] for tags, tab in table)
        for m in range(1 << len(splits))
    )


def calculations():
    q = 2**32 - 99
    B3 = F(4310388124879127346294362976003323888, q**4)
    assert B3**128 * 2**800 < 1
    assert B3**64 * 2**400 < 1
    B4 = F(12677, 10**6)
    assert B4**256 * 2**1600 < 1
    assert B4**128 * 2**800 < 1
    assert F(251, 250) * 10 * 48 < 512
    print("three groups on 128 words or four on 256 words give 100 and 50 bits")


def late(rows, b, k, o, p):
    H = 64 + o
    assert rows == ALL and 49 + o <= p <= 50 + o

    def cap(groups):
        return packed(rows, b, k, o, groups)

    both_fixed = packed(rows, b, k, o, [(ALL, H)], p)
    assert both_fixed < p, ("fixed", b, k, o, p)
    t = (H + 20) // 11
    d = (t + 1 + 20) // 10
    for end in ENDS:
        bound = cap([(INSIDE, H), ({end}, t + 1 + d), (ENDS - {end}, p + 7)])
        assert bound < p, ("local", b, k, o, p, end, bound)
    possible = set()
    if p >= 50 + o:
        for i in INSIDE:
            A = INSIDE - {i}
            if cap([(A, H), (rows - A, p + 6)]) >= p:
                possible.add(i)
    if possible:
        assert possible == {2, 5, 6}
        assert (b, k, o, p) in [(28, 0, 16, 66), (28, 3, 16, 66)]
        for i in possible:
            for j in (3, 4, 7):
                first = INSIDE - {i, j}
                bound = cap([(first, H), (rows - first - {j}, p + 5), ({j}, p + 6)])
                assert bound < p
        print("rank six", b, k, o, p, "possible deletions", sorted(possible))
    return int(bool(possible))


def verify():
    calculations()
    for n, e in [(8, 1), (8, 2), (9, 2)]:
        h = n - e
        width = 4 * (2 * n - e)
        m = (0, 10, 17)[e]
        out = Counter()
        for rowlist in all_masks(n, e):
            rows = frozenset(rowlist)
            for o in range((n * width + m - 11 * 7 * h) // (11 - n) + 1):
                H = width + o
                for block in range(23, 29):
                    for band in range(4):
                        all_rows = packed(rows, block, band, o, [(rows, H)])
                        out["layouts"] += 1
                        for p in range(7 * h + o, all_rows + 1):
                            out["ordinary"] += 1
                            assert n == 9
                            assert p < 7 * h + o + 3
                            if (
                                packed(
                                    rows, block, band, o, [(INSIDE, H), (ENDS, p + 7)]
                                )
                                < p
                            ):
                                continue
                            out["interior first"] += 1
                            out["rank six"] += late(rows, block, band, o, p)
        print("rows", n, "endpoints", e, dict(out))
    print("all full interior projections excluded")


if __name__ == "__main__":
    verify()
