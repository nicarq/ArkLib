from collections import Counter
from fractions import Fraction
from itertools import combinations, pairwise, product


def physical():
    residues = [(16768 - i * 256) % 11 for i in range(1, 8)]
    for count in range(3, 8):
        diameters = []
        for values in combinations(residues, count):
            diameters.append(
                max(min((a - b) % 11, (b - a) % 11) for a, b in combinations(values, 2))
            )
        d = min(diameters)
        assert d == (3, 4, 5, 5, 5)[count - 3]
        gaps = []
        for p in range(8, 212):
            if 11 * (p - 25) > 8 * (p - 7) + 17:
                continue
            assert p <= 78
            lower = p - (count * (p - 7) + 7 - count + 17) // 11
            upper = max(1, 2 * ((p - 8) // d)) + 2
            gaps.append(lower - upper)
        assert len(gaps) == 71 and min(gaps) >= 2
        print("moving", count, "minimum distance", d, "minimum rank gap", min(gaps))


def span(space, vector):
    return space | frozenset(x ^ vector for x in space)


def vectors():
    counts = Counter()
    for values in product(range(8), repeat=6):
        H = frozenset({0})
        first = set()
        for i, (x, y) in enumerate(pairwise(values)):
            if x in H:
                continue
            J = span(H, x)
            if y not in J:
                H = span(J, y)
                first.add(i)
        assert len(H) == 1 << (2 * len(first))
        known = [x in H for x in values]
        for a, b in pairwise(values):
            assert a in H or b in H or (a ^ b) in H
        whole = H
        for x in values:
            whole = span(whole, x)
        rank = len(whole).bit_length() - 1
        if not any(known):
            assert rank <= 1
            counts["no known vertex"] += 1
            continue
        test = H
        second = set()
        for i in range(5):
            if known[i] == known[i + 1]:
                continue
            other = values[i + int(known[i])]
            if other not in test:
                test = span(test, other)
                second.add(i)
        assert test == whole and first.isdisjoint(second)
        assert rank == 2 * len(first) + len(second)
        assert rank <= 2 * len(first | second)
        counts["both" if first and second else "one or neither"] += 1
    assert sum(counts.values()) == 8**6 and min(counts.values()) > 0
    print("binary paths", dict(counts))


def budget():
    q = 2**32 - 99
    tests = 6 * 10 * 512 * 9 * 8 * 4 * 2 * 5 * 2 * 2048 * q
    assert Fraction(251 * tests, 250 * 2**137) < Fraction(1, 2**66)
    print("two-stage projection price after early selection below 2^-66")


if __name__ == "__main__":
    physical()
    vectors()
    budget()
