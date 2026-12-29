from collections import Counter
from fractions import Fraction as F
from itertools import combinations

from capacity import allowed
from pairgap import census, source

assert __debug__


def required(G):
    raw = {16768 + 11 * g + i - 109 * 256 for g in G for i in range(11)}
    slots = raw | set(range(153, 185)) | {194}
    req = [set() for _ in range(30)]
    for c in slots:
        req[3 * c // 64].add(3 * c % 64)
    req[15] = {26, 27}
    req[29] = set(range(4, 12))
    return req


def relaxed(G, h):
    rows, _P, _M, _W = census(G, True)
    B = {b for b, r in enumerate(rows) if r}
    base = {b: {0} for b in B}
    base[29] = {0, 1, 2, 3, h}
    marks = [{p // 16 for p in row} for row in rows]
    req = required(G)
    tested = B - {29}
    for b in tested - {15}:
        assert b == 6 or max(req[b]) >= 2
    assert min(marks[6]) >= 3
    for b in tested:
        assert req[b] <= marks[b]
    for b in tested:
        base[b] = set()
    if h == 0:
        high = set(range(32, 64))
        empty = {b for b in tested if not req[b] & high}
        yield {b: base[b] | ({0} if b in empty else set()) for b in B}
        for b in tested:
            marks[b] &= high
            req[b] &= high
    if h < 4:
        cover = tested
    else:
        cover = B
    sets = []
    for n in range(len(cover), 0, -1):
        for group in combinations(cover, n):
            group = set(group)
            if any(group <= prev for prev in sets):
                continue
            required_slots = set.union(*(req[b] for b in group))
            possible_slots = set.intersection(*(marks[b] for b in group))
            if not possible_slots or not required_slots <= possible_slots:
                continue
            sets.append(group)
            yield {
                b: (base[b] - {h} if h >= 4 else base[b])
                | ({h} if b in group else set())
                for b in B
            }


def cases(G, h):
    free1 = set(range(68, 76)) - source(G)[0]
    assert bool(free1) == (tuple(sorted(G)) != (1018, 1019))
    fixed = {2} if free1 else {1, 2}
    for charges in relaxed(G, h):
        if h >= 4:
            yield {**charges, 29: fixed | (charges[29] & {h})}
        else:
            for j in sorted({0, 1, 3} - fixed):
                if j <= h:
                    yield {**charges, 29: fixed | {j}}


def verify():
    q = 2**32 - 99
    loss = (
        F(1, 2**1136)
        + 22 * F(2**29, q) ** 256
        + 32 * F(2**31, q) ** 256
        + F(11, q**4)
        + 2 * F(16, q) ** 2
        + F(2**257, q**256)
        + 8 * F(2**20, q) ** 256
        + F(2**18, q) ** 96
        + F(1, q**16)
        + 256 * F(1, 2**82)
    )
    assert loss < F(1, 2**53)
    assert 15808 + 109 * 128 == 29 * 1024 + 4 * 16
    assert {4 + i for i in range(8)} == set(range(4, 12))
    assert (109 - 3 * 110 // 4) * 8 == 216 and 2 * 109 == 218
    assert {(8 * i + 6 + j) % 16 for i in range(32) for j in range(2)} == {
        6,
        7,
        14,
        15,
    }
    assert {(16 * i + 14 + j) % 16 for i in range(32) for j in range(2)} == {14, 15}
    assert 128 * 2048 + 2 * 256 * 11 + 2 * 2048 * 11 + 7 * 256 == 153 * 2048 + 1280
    assert 256 * 32 == 4 * 2048
    assert 64 * 28 == 14 * 128
    for h in range(10):
        upper = Counter()
        for G in combinations(allowed(0), 2):
            for charges in cases(G, h):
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
        caps = (
            [7, 16, 2, 0, 0]
            if not h
            else ([5, 13, 3, 0, 0] if h < 4 else [4, 13, 2, 1, 0])
        )
        assert all(upper[j] <= cap for j, cap in enumerate(caps))


if __name__ == "__main__":
    verify()
