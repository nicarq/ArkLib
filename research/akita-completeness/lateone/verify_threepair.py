from bisect import bisect
from fractions import Fraction
from itertools import accumulate, combinations, product
from collections import Counter, defaultdict
from functools import cache

Q = 2**32 - 99
I = frozenset(range(1, 8))
Z = frozenset([0, 8])
ZERO = (0, -500, -500, -500)


def grouping():
    cases = defaultdict(set)
    for local_pairs in range(4):
        for assignments in product(range(4), repeat=3 - local_pairs):
            charges = Counter(x for x in assignments if x)
            h = max([0] + [n for n in charges.values() if n >= 2])
            m = (
                1
                + local_pairs
                + len(charges)
                + sum(charges.values())
                + 2 * assignments.count(0)
            )
            g = 1 + local_pairs + len(charges) + 2 * assignments.count(0)
            cases[2 * local_pairs, 2 * h].add((m, g))
    result = {}
    for k, tuples in cases.items():
        m = min(t[0] for t in tuples)
        assert {m} == {t[0] for t in tuples}
        g = max(t[1] for t in tuples)
        assert g == 7 - k[0] // 2 - (k[1] - 1 if k[1] else 0)
        result[k] = m, g
    assert len(result) == 7
    return result


def masks(d, h):
    out = []
    for six in combinations(I, 6):
        for local in combinations(six, d):
            for common in combinations(set(six) - set(local), h):
                flag = [int(i in local) + 2 * int(i in common) for i in range(9)]
                pairs = []
                for ij in combinations(six, 2):
                    yes = bool(set(ij).intersection(common))
                    price = set(ij).issubset(common)
                    kinds = [
                        0
                        if i in ij
                        else (1 if flag[i] == 1 else 2 if yes and flag[i] == 2 else 3)
                        for i in reversed(range(9))
                    ]
                    pairs.append((ij, price, tuple(kinds)))
                pairs.sort(
                    key=lambda x: (
                        x[1],
                        min(
                            (3 * (x[0][1] - x[0][0])) % 11,
                            (3 * (x[0][0] - x[0][1])) % 11,
                        ),
                    ),
                    reverse=True,
                )
                out.append((six, local, common, pairs))
    return out


def layout(block, band, weight):
    raw = defaultdict(list)
    position = {}
    for i in range(9):
        for x in range(256):
            a = (256 * (block * 8 - 124 + i) + x - 16768) // 11
            position[i, x] = a
            if a >= 0:
                raw[a].append((i, x))
    own = defaultdict(list)
    for cells in raw.values():
        for i in set(i for i, x in cells):
            out = sum(x // 64 != band for j, x in cells if j == i)
            n = sum(j == i for j, x in cells)
            which = next((j - i for j, x in cells if j != i), 0)
            own[i].append((which, n, out))
    prices = {}
    for ij in combinations(I, 2):
        i, j = ij
        parts = defaultdict(list)
        for x in range(256):
            parts[position[i, x], position[j, x]].append(x)
        strips = list(parts.values())
        for full in (False, True):
            fees = [sum(full or x // 64 != band for x in edge) for edge in strips]
            for k in range(1, len(strips) - 1):
                a, b = strips[k : k + 2]
                if len(a) <= weight and len(a) + len(b) == fees[k] + fees[k + 1] == 11:
                    fees[k] += 1
                    fees[k + 1] -= 1
            prices[ij, full] = tuple(accumulate(sorted(fees)))

    records = []
    for i in reversed(range(9)):
        full = sorted(c for _, w, c in own[i] if w == 11)
        cuts = [f for f in own[i] if f[1] < 11]
        assert len(cuts) <= 2
        opts = []
        for m in range(len(cuts) + 1):
            for subset in combinations(cuts, m):
                rights = any(j == 1 for j, w, c in subset)
                lefts = any(j == -1 for j, w, c in subset)
                late = sum(w for j, w, c in subset if j == 0 or i in I)
                opts.append(
                    (
                        2 * lefts + rights,
                        sum(w for _, w, c in subset),
                        late,
                        sum(f[2] for f in subset),
                        m - int(rights),
                    )
                )
        records.append((tuple(accumulate(full)), opts))

    @cache
    def row(j, q, cap, end):
        vec = [-500] * 4
        fees, states = records[j]
        for ab, w, z, c, k in states:
            if cap < w or end < z or q < c:
                continue
            n = min((cap - w) // 11, (end - z) // 11, bisect(fees, q - c))
            vec[ab] = max(vec[ab], k + n)
        return tuple(vec)

    def trial(p, q, end):
        data = [
            (
                ZERO,
                row(i, q, 15, 256),
                row(i, q, p + 1, 256),
                row(i, q, 256, 256 if i in I else end),
            )
            for i in range(9)
        ]
        ranks = {
            ij: 1 + bisect(fees, p + 1 if ij[1] else q) for ij, fees in prices.items()
        }

        @cache
        def run(seq):
            a, b = 0, -500
            for j, t in enumerate(seq):
                u, v, w, x = data[j][t]
                a, b = max(a + u, b + v), max(a + w, b + x)
            return a

        def test(edges, dup):
            for ij, both, seq in edges:
                r = ranks[ij, False]
                if both:
                    r = min(r, ranks[ij, True])
                if r + run(seq) < p:
                    return False
                if dup and r + 5 + run((0,) + seq[1:8] + (0,)) < p:
                    return False
            return True

        return test

    return trial


def check():
    assert 8 ** (7 * 256) * Fraction(8**3, Q) ** 240 < Fraction(1, 2**143)
    assert Fraction(8**4, Q) ** 17 < Fraction(1, 2**339)
    assignments = grouping()
    masks_by = {k: masks(*k) for k in assignments}
    total = 0
    survivors = []
    for b in range(23, 29):
        for band in range(4):
            trial = layout(b, band, 3)
            for k, (m, g) in assignments.items():
                small = g - int(k in ((0, 0), (0, 4)))
                for c, v, add in ((0, 0, 1), (1, 0, g), (1, 1, g + 5), (2, 1, g + 1)):
                    floor = 8 * m + 4 * c - v - (g if c else small)
                    for p in range(211, floor, -1):
                        test = trial(p, p - floor, p + add)
                        total += len(masks_by[k])
                        for six, local, common, edges in masks_by[k]:
                            if test(edges, c == v == 1):
                                assert not layout(b, band, 4)(p, p - floor, p + add)(
                                    edges, c == v == 1
                                )
                                survivors.append(
                                    (
                                        b,
                                        band,
                                        min(I - set(six)),
                                        len(local),
                                        len(common),
                                        c,
                                        v,
                                        p,
                                    )
                                )
        print("through block", b, total, "profiles", flush=True)
    print("three-slot survivors", survivors)
    assert survivors == [(28, 0, 4, 0, 0, 0, 0, 58)]
    assert total == 7112112
    print("four-slot survivors 0")


check()
