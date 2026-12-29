from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product

from polynomial import Q

assert __debug__
EPS = F(24542, 10000 * 2**136)
FIXED = (1, F(1, 2))
BINARY = tuple(product(range(2), repeat=2))


def _counts(row):
    t = int(row[0] != 0)
    k = sum(x != 0 for x in row[1:])
    return 14 + 6 * t + 6 * (3 - k), 40 - 26 * t


def _price(row, weights):
    savings = sum(w * (32 - n) for w, n in zip(weights, _counts(row), strict=True))
    return min(1, max(0, 1 - F(40, 64) * savings))


def _affine_supports():
    spaces = {frozenset([0])}
    for _ in range(4):
        spaces |= {v | frozenset(x ^ y for y in v) for v in spaces for x in range(16)}
    return {frozenset(x ^ y for y in v) for v in spaces for x in range(16)}


def _subsets(v):
    for n in range(len(v) + 1):
        yield from combinations(v, n)


def _binary_check():
    rows = list(product(range(2), repeat=4))
    cost = [_price(row, FIXED) for row in rows]
    assert cost == [1] + [0] * 15
    for i, row in enumerate(rows):
        assert cost[i] == min(_price(row, w) for w in BINARY)
        for n in _counts(row):
            assert sum((n + j) // 32 for j in range(32)) == n
    by_rank = Counter()
    tested = loose = 0
    for support in _affine_supports():
        rank = len(support).bit_length() - 1
        by_rank[rank] += 1
        target = F(int(0 in support), 2**rank)
        assert sum(cost[i] for i in support) / F(len(support)) == target
        peak = fine = 0
        for event in _subsets(support):
            tested += 1
            gain = sum(
                max(0, sum(32 - _counts(rows[i])[a] for i in event)) for a in range(2)
            )
            peak = max(peak, (len(event) - F(40, 64) * gain) / len(support))
            adaptive = sum(max(0, 32 - n) for i in event for n in _counts(rows[i]))
            fine = max(fine, (len(event) - F(40, 64) * adaptive) / len(support))
        assert target == fine <= peak
        loose += peak > target
    assert loose == 10
    print("coarse gaps", loose)
    assert sum(by_rank.values()) == 307
    print("binary supports", sorted(by_rank.items()), "events", tested)


def _check_projections(q):
    full = list(product(range(q), repeat=4))
    reduced = [v for v in full if sum(v) % q == 1]
    assert len(reduced) == q**3
    for j in range(4):
        for group in (full, reduced):
            law = Counter(v[:j] + v[j + 1 :] for v in group)
            assert len(law) == q**3 and set(law.values()) == {len(group) // q**3}
    assert sum(_price(v, FIXED) for v in reduced) == 0
    assert sum(_price(v, FIXED) for v in full) == 1
    best = min(sum(_price(v, w) for v in reduced) for w in BINARY)
    assert best >= 1
    print("field", q, "binary minimum total", best, "fractional", 0, "full", 1)


def _budget():
    assert Q == 4294967197
    assert EPS * Q**4 < F(1, 104)
    assert EPS * Q**5 // 1 == 41174638
    assert all(
        any(_price(v, w) == 1 for v in [(0, 1, 0, 0), (1, 0, 0, 0)]) for w in BINARY
    )
    print("rank four ratio above", 104, "affordable rank five events", EPS * Q**5 // 1)


if __name__ == "__main__":
    _binary_check()
    for q in (2, 3, 5, 7):
        _check_projections(q)
    _budget()
