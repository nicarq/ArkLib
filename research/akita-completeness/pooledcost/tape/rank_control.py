from collections import defaultdict
from itertools import combinations
from random import Random

Q = 2**32 - 99
rng = Random(0x5227)


def reduce_until(rows, threshold):
    pivots = {}
    for row in rows:
        while row:
            i = min(row)
            if i not in pivots:
                inv = pow(row[i], -1, Q)
                pivots[i] = {k: w * inv % Q for k, w in row.items()}
                break
            b = row[i]
            for k, w in pivots[i].items():
                y = (row.get(k, 0) - b * w) % Q
                if y:
                    row[k] = y
                else:
                    row.pop(k, None)
        if len(pivots) >= threshold:
            return
    raise AssertionError((len(pivots), threshold))


def check(p, mode):
    matrix = [{} for _ in range(256)]
    entries = {}
    internal = defaultdict(int)
    for r in p:
        g = rng.randrange(1, Q) if mode in (2, 3) else 1
        for start in range(r - 11, 256, 11):
            if start + 11 <= 0:
                continue
            if mode == 0:
                l, eps = 1, 1
            elif mode == 1:
                l, eps = 1 + r, (-1) ** ((start + 11) // 11)
            elif mode == 2:
                l = rng.randrange(1, 7) if start >= 0 else 20 + r
                eps = rng.choice([-1, 1])
            else:
                if start >= 0 and start != r + 11 and rng.randrange(5):
                    continue
                l = 500 + r if start < 0 else rng.randrange(1, 7)
                eps = rng.choice([-1, 1])
            entries[start] = (l, eps * g % Q)
            if 10 <= start <= 245:
                internal[r] += 1
            for u in range(11):
                j = start + u
                if not 0 <= j < 256:
                    continue
                assert (l, u) not in matrix[j]
                matrix[j][l, u] = g * eps % Q
    assert all(internal[r] for r in p)
    labels = {l for l, _ in entries.values()}
    for j, A in enumerate(matrix):
        assert A == {
            (entries[j - u][0], u): entries[j - u][1]
            for u in range(11)
            if j - u in entries
        }
    a = 0
    loss = 0
    while a < 44:
        remaining = {l for start, (l, x) in entries.items() if start + 11 > a}
        started = {l for start, (l, x) in entries.items() if start >= a}
        if started == remaining:
            break
        length = max(
            t + 11 - a
            for t, (l, x) in entries.items()
            if l in remaining - started and t + 11 > a
        )
        assert 1 <= length <= 10
        after = {l for start, (l, x) in entries.items() if start + 11 > a + length}
        loss += length - len(remaining - after)
        a += length
        assert loss >= sum((t + 1) % 11 not in p for t in range(a))
    if a >= 44:
        current = {l for start, (l, _) in entries.items() if start + 11 > a}
        started = {l for start, (l, _) in entries.items() if start >= a}
        assert a <= 53 and loss - len(current - started) >= 4
    elif a >= 11:
        assert loss >= 3
    if a < 11:
        holes = [A.copy() for j, A in enumerate(matrix) if j >= a and j % 11 not in p]
        reduce_until(holes, 3)
    reduce_until(matrix, len(labels) + 3)
    return a


def cutoff():
    for k in range(1, 9):
        for phases in combinations(range(11), k):
            for a in range(44, 54):
                gain = sum((j + 1) % 11 not in phases for j in range(a))
                left = sum((a - j) % 11 in phases for j in range(1, 11))
                assert gain - left >= 4
    phases = [(16768 - 256 * r) % 11 for r in (71, 73)]
    assert phases == [0, 5]
    starts = [s for s in range(-10, 256) if s % 11 in phases]
    a = 0
    while a < 256:
        (previous,) = [s for s in starts if s < a < s + 11]
        end = min(previous + 11, 256)
        if end == 256:
            lost = [s for s in starts if s + 11 > a]
            assert a == 253 and lost == [247, 253]
            assert [j - previous for j in range(a, end)] == [6, 7, 8]
        a = end
    print("surplus on [44,53] and clipped endpoint control 71 73")


cutoff()
cases = long = 0
for k in range(1, 9):
    for p in combinations(range(11), k):
        for mode in range(4):
            n = check(p, mode)
            long += n >= 11
            cases += 1
print("deterministic finite-field controls", cases, "reaching long trim", long)
