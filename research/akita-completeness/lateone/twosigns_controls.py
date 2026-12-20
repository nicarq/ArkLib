from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product

import twosigns
from controls import linear_slots
from rankone import ALL, ENDS, INTERIORS, ROWS

counts = Counter()


@cache
def source(block):
    return tuple(linear_slots(ALL, block))


@cache
def labels(block, row):
    return [part[row] for part in source(block) if row in part]


@cache
def table(block, held):
    parts = [item for item in source(block) if item.keys().isdisjoint(held)]
    costs = []
    for i in ROWS:
        middle = {(0, 0)}
        left = [0]
        right = [0]
        for item in parts:
            if i not in item:
                continue
            width = len(item[i])
            if i - 1 in item:
                left.append(width)
            elif i + 1 in item:
                right.append(width)
            else:
                middle |= {(w + width, n + 1) for w, n in middle}
        prices = [0] * 257
        for w, n in middle:
            prices[w] = max(prices[w], n)
        for j in range(1, 257):
            prices[j] = max(prices[j], prices[j - 1])
        costs.append((left, right, prices))
    return costs


@cache
def capacity(block, held, moving, q, duplicate):
    original = twosigns.pack(
        twosigns.avoiding(block, held),
        q,
        (0,) * 9,
        tuple(
            q
            if row in ENDS
            else (min(len(labels(block, t)) for t in held) + 5 if row in moving else 1)
            if duplicate
            else q - int(row not in moving)
            for row in ROWS
        ),
    )
    rank = {False: 0}
    ceiling = min(len(labels(block, t)) for t in held) + 5
    for i in reversed(ROWS):
        cap = q
        if i in INTERIORS:
            if duplicate:
                cap = min(q, ceiling if i in moving else 1)
            elif i not in moving:
                cap -= 1
        left, right, prices = table(block, held)[i]
        nxt = {}
        for a, b in product(left, right):
            if bool(b) not in rank or a + b > cap:
                continue
            cost = rank[bool(b)] + int(bool(b)) + prices[cap - a - b]
            nxt[bool(a)] = max(cost, nxt.get(bool(a), 0))
        rank = nxt
    counts["independent packings"] += 1
    assert rank[False] == original
    return rank[False]


@cache
def charges(block, i, j, start):
    incoming = labels(block, i)
    row = labels(block, j)
    index = {c: a for a, sites in enumerate(incoming) for c in sites}
    d = min(256 * (j - i) % 11, 256 * (i - j) % 11)
    assert d == twosigns.distances(i, j)
    assert len(row) == len(twosigns.fragments(block, j))
    if block >= 24:
        assert all(
            sum(index[c] % 2 == phase for c in fragment) <= 11 - d
            for fragment in row
            for phase in (0, 1)
        )
    assigned = set()
    best = {0: 0}
    for a in range(start, len(row) - 1, 2):
        end = max(row[a])
        assert index[end] == index[end + 1]
        bridge = index[end]
        assert bridge not in assigned
        assigned.add(bridge)
        price = min(len(incoming[bridge] & row[b]) for b in (a, a + 1))
        after = {}
        for n, bill in best.items():
            for use in (0, 1):
                after[n + use] = min(after.get(n + use, 999), bill + use * price)
        best = after
    counts["pair partitions"] += 1
    return len(row), best


@cache
def upper(block, i, j, q):
    answers = []
    for start in (0, 1):
        n, prices = charges(block, i, j, start)
        allowed = max(k for k, price in prices.items() if price <= q)
        answers.append(n - max(prices) + allowed)
    counts["pair tests"] += 1
    return min(answers)


if __name__ == "__main__":
    for b, i, j in product(range(24, 29), INTERIORS, INTERIORS):
        if i != j:
            for q in range(1, 75):
                assert upper(b, i, j, q) == twosigns.upper(b, i, j, q)
    twosigns.remaining = capacity
    twosigns.upper = upper
    twosigns.scan()
    print("additional checks", dict(counts))
    tests = 6 * 6 * 512 * 4 * 9 * 128 * 64
    assert tests < 2**33
    assert Fraction(251, 250) * tests * Fraction(1, 2**137) < Fraction(1, 2**104)
    print("additional one-sign projection cost after early selection below 2^-104")
