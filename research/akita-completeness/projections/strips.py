from collections import Counter
from fractions import Fraction
from itertools import permutations
from math import ceil

Q = 2**32 - 99
WIDTH = 256


def digits(slot):
    return {divmod(8 * slot + k, 11) for k in range(8)}


def top(slot):
    return any(k == 10 for _, k in digits(slot))


def physical(block, row, column):
    return divmod(WIDTH * (8 * block - 124 + row) + column - 16768, 11)


def spans(block, i, j):
    parts = []
    for column in range(WIDTH):
        a, x = physical(block, i, column)
        b, y = physical(block, j, column)
        if not parts or parts[-1][0] != (a, b):
            parts.append(((a, b), []))
        parts[-1][1].append((x, y))
    return parts


def check_walk(block, i, j):
    distance = min(3 * (i - j) % 11, 3 * (j - i) % 11)
    parts = spans(block, i, j)
    assert 3 <= len(parts) <= 49
    long_edges = 0
    controls = Counter()
    for k, (_, pairs) in enumerate(parts):
        if 0 < k < len(parts) - 1:
            assert len(pairs) in (distance, 11 - distance)
            if len(pairs) == 11 - distance:
                assert any(top(x) != top(y) for x, y in pairs)
                long_edges += 1
        for step in (1, -1):
            if not 0 <= k - step < len(parts):
                continue
            current = parts[k][0][0]
            if parts[k - step][0][0] == current:
                continue
            pivot = 0 if step == 1 else 10
            assert pairs[0 if step == 1 else -1][0] == pivot
            if len(pairs) != 1 or not 0 <= k + step < len(parts):
                continue
            new, common = parts[k + step]
            assert new[0] == current
            assert common[0 if step == 1 else -1] == (pivot + step, pivot)
            group = 0 if step == 1 else 7
            assert {g for g, _ in digits(pivot)} == {group}
            free = {(g, d) for g, d in digits(pivot + step) if g != group}
            assert {g for g, _ in free} == {group + step}
            assert len(free) == 5
            assert sorted(d for _, d in free) == list(
                range(5) if step == 1 else range(6, 11)
            )
            controls[step, min(2, len(common))] += 1
    assert long_edges > 0
    return distance, controls


def physical_checks():
    lengths = Counter()
    controls = Counter()
    for block in range(23, 29):
        for i, j in permutations(range(9), 2):
            d, counts = check_walk(block, i, j)
            lengths[d] += 1
            controls.update(counts)
    assert sum(lengths.values()) == 432
    assert set(controls) == {(a, b) for a in (-1, 1) for b in (1, 2)}
    print(
        "distances", sorted(lengths.items()), "adjacent tests", sorted(controls.items())
    )
    pairs = []
    for block in range(24, 29):
        choices = {}
        for i in range(1, 8):
            _, start = physical(block, i, 0)
            left, right = (-start) % 11, (start + WIDTH) % 11
            if min(left or 11, right or 11) <= 2:
                choices[i] = (start, left, right)
        assert len(choices) <= 2
        for z in choices.values():
            assert z in ((9, 2, 1), (10, 1, 2))
        if len(choices) == 2:
            i, j = choices
            assert j - i == 4
            pairs.append((block, i, j))
    print("possible ordered-by-index pairs with cut lengths one and two", pairs)


def price():
    half = Fraction(5 * 8**7 * 256, Q) ** WIDTH
    high = 8 ** (5 * WIDTH) * Fraction(8**3, Q) ** 194
    low = Fraction(8**6, Q) ** (WIDTH - 193)
    assert half * 2**173 < 1
    assert high * 2**621 < 1 and low * 2**881 < 1
    trials = 6 * 9 * 8 * 4 * 2048 * Q
    charge = trials * 2**18 * (Fraction(1, 2**137) + half + high + low)
    assert Fraction(251, 250) * charge * 2**64 < 1
    print("single mismatch bits", 173, "rank split bits", 621, 881)
    print(
        "trial factor",
        trials,
        "charge ceil in 2^-80",
        ceil(Fraction(251, 250) * charge * 2**80),
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    physical_checks()
    price()
