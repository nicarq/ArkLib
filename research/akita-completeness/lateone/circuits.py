from collections import Counter
from itertools import combinations, product

from rankone import ALL, ENDS, INTERIORS, subsets


def spacing(rows):
    return min((3 * (i - j)) % 11 for i in rows for j in rows if i != j)


def widths(block, chosen):
    bounds = {0, 256}
    for i in chosen:
        residue = (16768 - 256 * (8 * block - 124 + i)) % 11
        bounds.update(range(residue, 256, 11))
    bounds = sorted(bounds)
    return [y - x for x, y in zip(bounds, bounds[1:])]


def paths():
    count = Counter()
    for size, block in product((2, 3), range(23, 29)):
        for chosen in subsets(ALL, size):
            cuts = widths(block, chosen)
            d = spacing(chosen)
            assert min(cuts[1:-1]) == d
            assert len(cuts) + size - 1 <= 25 * size
            count[size] += 1
            if size == 2 and d == 3:
                long = [j for j, w in enumerate(cuts) if w == 8]
                assert all(y - x >= 2 for x, y in zip(long, long[1:]))
                left = len(cuts) + 1 - len(long)
                assert left <= 26
                count["after matching", left] += 1
    print("physical paths", dict(count))


def separated(classes):
    return any(spacing(T) >= 2 for T in product(*classes))


def supports():
    assert all(max(map(spacing, combinations(T, 2))) >= 2 for T in subsets(ALL, 3))
    for h in (2, 3):
        for rows in subsets(INTERIORS, h):
            T = rows | ENDS if h == 2 else rows
            assert max(map(spacing, combinations(T, 2))) >= 3
    bad = []
    for A in subsets(ALL, 2):
        for B in subsets(ALL - A, 2):
            for C in subsets(ALL - A - B, 2):
                if not min(A) < min(B) < min(C) or separated((A, B, C)):
                    continue
                bad.append((A, B, C))
                assert ENDS <= A | B | C
                for i in ALL - A - B - C:
                    for j in range(3):
                        classes = [A, B, C]
                        classes[j] |= {i}
                        assert separated(classes)
                    extended = A, B, C, frozenset({i})
                    assert any(separated(T) for T in combinations(extended, 3))
    print("three classes without separated representatives", len(bad))
    assert len(bad) == 5


def upper_pair(q):
    four = 3 + (q - 3) // 4
    three = min(3 + (q - 3) // 3, max(26, (q + 55) // 5))
    return max(four, three)


def arithmetic():
    for s, last in ((1, 46), (2, 103)):
        values = [
            q for q in range(s, 212) if 11 * (q + 14 - 25 * s) <= (9 - s) * q + 17
        ]
        assert max(values) == last
        print("post rank", s, "maximum exterior allowance", last)
        for q in values:
            if s == 1:
                assert 11 * (q + 14 - (q // 2 + 3)) > 7 * q + 17
            else:
                assert 11 * (q + 14 - (q // 2 + 4)) > 6 * q + 17
                assert 11 * (q + 14 - 2 * upper_pair(q)) > 5 * (q - 1) + 17
    print("no high band survives")


if __name__ == "__main__":
    paths()
    supports()
    arithmetic()
