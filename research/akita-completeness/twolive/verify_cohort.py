from bisect import bisect_right
from collections import defaultdict
from functools import cache
from itertools import accumulate, combinations, product
from pathlib import Path

ALL = frozenset(range(9))
ENDS = frozenset([0, 8])
MID = ALL - ENDS
Q = 2**32 - 99


def grid(block):
    labels = defaultdict(list)
    order = {}
    for row in range(9):
        for x in range(256):
            label = ((block * 8 - 124 + row) * 256 + x - 16768) // 11
            order[row, x] = label
            if label >= 0:
                labels[label].append((row, x))
    rows = [{} for i in ALL]
    for label, cells in labels.items():
        for row, x in cells:
            rows[row].setdefault(label, []).append(x)
    edges = {}
    for i, j in combinations(ALL, 2):
        both = defaultdict(list)
        for x in range(256):
            both[order[i, x], order[j, x]].append(x)
        edges[i, j] = list(both.values())
    return labels, rows, edges


def columns(address, band):
    slots = set()
    for i in address:
        slots.update(
            range(64 * band + max(8 * i - 4, 0), 64 * band + min(64, 8 * i + 4))
        )
    return frozenset(range(256)) - slots


def ranked(parts, prices, improved):
    costs = [len(prices.intersection(part)) for part in parts]
    raw = tuple(accumulate(sorted(costs)))
    if improved:
        for t in range(1, len(parts) - 1):
            a, b = parts[t : t + 2]
            if len(a) <= 3 and len(a) + len(b) == 11 and costs[t] + costs[t + 1] == 11:
                costs[t] += 1
                costs[t + 1] -= 1
    curve = tuple(accumulate(sorted(costs)))
    assert all(a <= b for a, b in zip(raw, curve))
    return curve


def row_options(i, labels, row, prices):
    complete = tuple(
        accumulate(
            sorted(len(prices.intersection(x)) for x in row.values() if len(x) == 11)
        )
    )
    cuts = [k for k, slots in row.items() if len(slots) < 11]
    result = []
    for bits in product((False, True), repeat=len(cuts)):
        keep = [k for k, b in zip(cuts, bits) if b]
        nextrow = {j for k in keep for j, x in labels[k] if j != i}
        left = int(i - 1 in nextrow)
        right = int(i + 1 in nextrow)
        width = sum(len(row[k]) for k in keep)
        exterior = sum(len(prices.intersection(row[k])) for k in keep)
        unshared = sum(len(row[k]) for k in keep if all(j == i for j, x in labels[k]))
        result.append((left + 2 * right, width, exterior, unshared, len(keep) - right))
    return complete, result


def sweep(block, band, X, improved=False):
    data = TABLE[block]
    labels, rows, edges = data
    live = X | ENDS
    held = MID - X
    masks = [columns(s, band) for s in (ALL, live)]
    options = [
        [row_options(i, labels, rows[i], area) for i in range(9)] for area in masks
    ]
    pairs = list(combinations(sorted(live), 2))
    curves = [{u: ranked(edges[u], area, improved) for u in pairs} for area in masks]

    @cache
    def matrix(i, area, cap, ext, p):
        complete, cases = options[area][i]
        z = [-999] * 4
        for edge, w, f, e, n in cases:
            if f > ext or w > cap:
                continue
            count = min(bisect_right(complete, ext - f), (cap - w) // 11)
            if i in ENDS:
                count = min(count, (p + 3 - e) // 11)
            if count >= 0:
                z[edge] = max(z[edge], n + count)
        return z

    def check(p, q, A, D):
        rank = 1 if not A else 2
        group = [X] if rank == 1 else [A, live - A]
        target = X if rank == 1 else live
        for i, j in pairs:
            if i not in target or j not in target:
                continue
            first = {i, j}
            related = set().union(*(G for G in group if G & first))
            rankcaps = []
            if rank == 2:
                rankcaps.append(1 + bisect_right(curves[0][i, j], q))
            if any(first <= g for g in group):
                rankcaps.append(1 + bisect_right(curves[1][i, j], q + 1 - rank))
            if D == first:
                rankcaps.append(5)
            if rank == 1:
                related = live
            v, w = 0, -999
            for l in range(8, -1, -1):
                if l in first:
                    w = -999
                    continue
                area = int(l in held or l in related)
                ext = q - rank if l in held else q if not area else q + 1 - rank
                cap = p if l in held else 15 if l in D else 256
                a, b, c, d = matrix(l, area, cap, ext, p)
                v, w = max(v + a, w + c), max(v + b, w + d)
            if v + min(rankcaps) < p:
                return False
        return True

    def gate(c, p, i):
        q = p - 21 - 4 * c
        if i < 0:
            return check(p, q, None, set())
        if q < 2:
            return False
        A = X - {i}
        if not check(p, q, A, set()):
            return False
        return c == 2 or any(
            check(p, q, A, set(d)) for d in combinations(sorted(live - A), 2)
        )

    return gate


def entropy():
    for d, t, f in [(1, 194, 5), (2, 73, 2), (3, 6, 0)]:
        assert (8 ** (256 * f)) * (8 ** (3 * t)) * (2**137) < Q**t
        n = 257 - t
        if d <= 2:
            assert (8 ** ((11 - f) * n)) * (2**137) < Q**n
        else:
            assert (8 ** (5 * 256 + 4 * n)) * (2**137) < Q**n
        early = {(8 * j + r) // 11 for j in range(d) for r in range(8)}
        assert early == set(range(d))
        fresh = sum((8 * d + r) // 11 not in early for r in range(8))
        assert fresh == f
    assert sum((32 + r) // 11 == 3 for r in range(8)) == 7
    assert sum((8 + r) // 11 == 1 for r in range(8)) == 5


def read(path):
    counts = {}
    tails = set()
    for line in Path(path).read_text().splitlines():
        label, *rest = line.split()
        nums = tuple(map(int, rest))
        if label == "count":
            counts[nums[:2]] = list(nums[2:])
        else:
            assert label == "tail"
            tails.add(nums)
    return counts, tails


def main():
    entropy()
    counts = defaultdict(lambda: [0, 0])
    tails = set()
    for B, Y in product(range(23, 29), range(4)):
        for x in combinations(sorted(MID), 3):
            X = frozenset(x)
            bits = sum(1 << i for i in X)
            gate = sweep(B, Y, X)
            weighted = sweep(B, Y, X, True)
            for c in [1, 2]:
                for p in range(22 + 4 * c, 212):
                    for i in [-1, *x]:
                        if i >= 0 and p == 22 + 4 * c:
                            continue
                        state = counts[c, 1 + int(i >= 0)]
                        state[0] += 1
                        if gate(c, p, i):
                            state[1] += 1
                            tails.add((B, Y, bits, c, p, i))
                            assert not weighted(c, p, i)
    plain, a = read("cohort_plain.log")
    sharp, b = read("cohort.log")
    assert dict(counts) == plain and tails == a
    assert not b and {k: [t, 0] for k, (t, z) in counts.items()} == sharp
    print(
        "reverse transfers",
        sum(t for t, n in counts.values()),
        "plain matches",
        len(tails),
        "weighted survivors",
        len(b),
    )


TABLE = {B: grid(B) for B in range(23, 29)}
if __name__ == "__main__":
    main()
