from collections import Counter
from functools import cache
from itertools import combinations, pairwise

assert __debug__


def residue(k):
    return (k - 28) % 64 // 8


def active(m, t):
    return t == 109 or (m >> (t % 8)) & 1


def raw(g):
    start = 16768 + 11 * g
    return range(start // 256, (start + 10) // 256 + 1)


@cache
def allowed(m):
    return tuple(g for g in range(1024) if all(active(m, t) for t in raw(g)))


def direct_gap(m):
    return {k for k in range(64) if not active(m, residue(k))}


@cache
def hit(s):
    return {(3 * (s + i)) % 64 for i in range(11)}


def failed(k, m):
    count = 12
    for b in range(12, 30):
        z = (b - 12) * 1024 + 16 * k
        if z < 3520:
            count += active(m, z // 32)
        elif z < 3520 + 110 * 128:
            t = (z - 3520) // 128
            assert t % 8 == residue(k)
            count += active(m, t)
        else:
            count += z < 3908608 // 128 - 12 * 1024
    return count


def basic():
    totals = [[0] * 6 for _ in range(9)]
    for m in range(256):
        a = m.bit_count()
        pool = allowed(m)
        gaps = direct_gap(m)
        slots = {k: failed(k, m) for k in gaps}
        starts = sorted({11 * g % 64 for g in pool})
        for group in combinations(starts, 1 if a else 2):
            missing = gaps - set.union(*(hit(s) for s in group))
            values = [
                len(pool),
                len(missing),
                sum(k + 32 in missing for k in missing),
                sum(slots[k] for k in missing),
                max((slots[k] for k in missing), default=0),
                sum(slots[k] >= 15 for k in missing),
            ]
            totals[a] = list(map(max, totals[a], values))
        if a != 1 or m == 16:
            continue
        by_start = [set() for _ in range(64)]
        for g in pool:
            rows = {(123 + t + e) // 8 for t in raw(g) for e in [0, 1]}
            rows &= set(range(24, 29))
            assert len(rows) <= 1
            by_start[11 * g % 64] |= rows
        for s in starts:
            d = gaps - hit(s)
            if len(d) < 47:
                continue
            for k in d if len(d) == 48 else {-1}:
                possible = set.union(
                    *(by_start[j] for j in starts if not (d - {k}) & hit(j))
                )
                assert len(possible) < 5
    for a, values in enumerate(totals):
        print(a, *values)
    assert [row[1] for row in totals] == [51, 48, 43, 38, 32, 24, 16, 8, 0]
    assert [row[2] for row in totals] == [20, 16, 16, 11, 11, 6, 6, 0, 0]


def frontier(m, n):
    starts = Counter(11 * g % n for g in allowed(m))
    gaps = direct_gap(m)
    free = [c for c in range(n) if all(k in gaps for k in range(3 * c % n, 64, n))]
    active_count = sum(starts.values())
    ans = [active_count] + [-1] * len(free)
    prefix = [0]
    for j in range(-11, 2 * n):
        prefix.append(prefix[-1] + starts[j % n])

    def loss(i, j):
        return prefix[j + 12] - prefix[max(j + 1, i + 12)]

    for h, f in enumerate(free):
        choices = free[h:]
        cum = [0] + [2048] * (len(choices) - 1)
        wrap = [loss(i, f + n) for i in choices]
        costs = [[loss(i, j) for i in choices[:k]] for k, j in enumerate(choices)]
        for u in range(1, len(choices) + 1):
            avoid = active_count - min(v + t for v, t in zip(cum, wrap))
            ans[u] = max(ans[u], avoid)
            cum = [2048] * u + [
                min(v + t for v, t in zip(cum, costs[k]))
                for k in range(u, len(choices))
            ]
    assert all(x >= y >= 0 for x, y in pairwise(ans))
    if free:
        assert ans[1] == max(
            sum(starts[j] for j in starts if (c - j) % n >= 11) for c in free
        )
        assert ans[-1] == sum(
            starts[j] for j in starts if all((c - j) % n >= 11 for c in free)
        )
    return ans


def counts(n):
    sizes = [
        1,
        2,
        3,
        6,
        8,
        12,
        16,
        24,
        32,
        48,
        64,
        96,
        128,
        192,
        256,
        384,
        512,
        640,
        752,
    ]
    tables = [frontier(m, n) for m in range(256)]
    print("N", *sizes)
    for cap in [0, 1, 3, 6]:
        maxima = Counter()
        for m, table in enumerate(tables):
            for u, v in enumerate(table):
                occupied = v + cap * (64 // n) * min(u, n // 6)
                if occupied >= 1 + (m == 0):
                    maxima[u] = max(maxima[u], occupied)
        print(
            n,
            cap,
            maxima[1],
            *(max(u for u, v in maxima.items() if v >= k) for k in sizes),
        )
        assert maxima[1] == (751 if n == 64 else 510) + cap * (64 // n)


if __name__ == "__main__":
    basic()
    counts(64)
    counts(32)
