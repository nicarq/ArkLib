from collections import Counter, defaultdict
from functools import cache


@cache
def placements():
    starts = defaultdict(list)
    for i in range(2560):
        end = min(i + 27, 2560)
        rows = tuple(range(6 * i // 256, (6 * end - 1) // 256 + 1))
        assert len(rows) <= 2 and 6 * (end - i) < 256
        starts[rows].append(i)
    return starts


@cache
def high(v, e0, rows):
    counts = Counter([0, 1, 2] * 8)
    for k in [*range(24, 48), 58, 59]:
        cell = 512 * k + v
        if cell < 15808:
            r = (cell - 12288) // 32
            if r >= 65:
                counts[5] += 1
            elif r in rows or (e0 and r >= 60):
                counts[8] += 1
        elif cell < 29760:
            r = (cell - 15808) // 128
            if r in rows or r >= (60 if e0 else 65):
                counts[6] += 1
        elif 30128 <= cell < 30448 or 30464 <= cell < 30528:
            counts[7] += 1
        elif cell < 30536:
            counts[8] += 1
    assert sum(counts.values()) <= 50
    return tuple(counts[i] for i in range(10))


def band(j):
    return sum(j >= start for start in (80, 240, 272))


def removed(zero):
    return Counter((240 + b * 80 + d) % 512 for b in zero for d in range(80))


@cache
def layouts(e0):
    cases = []
    for rows, starts in placements().items():
        live = {(15808 + 128 * r + offset) // 1024 for r in rows for offset in (0, 127)}
        zero = set(range(16, 22 + int(not e0))) - live
        if max(rows) < 32 and not e0:
            zero.add(13)
        if min(rows) >= 32:
            zero.add(12)
        counts = removed(zero)
        shape = Counter()
        for j in range(512):
            i = band(j)
            k = (4 if i == 1 else 5) - counts[j]
            assert k > 0
            if j >= 240:
                state = "none"
            elif j // 8 in zero:
                state = "empty"
            elif j // 8 in (12, 13):
                state = "weak"
            else:
                state = "normal"
            v = 171 * (j - 2) % 512
            shape[i, k, state, high(v, e0, rows)] += 1
        cases.append((tuple(sorted(zero)), shape, starts))
    return cases
