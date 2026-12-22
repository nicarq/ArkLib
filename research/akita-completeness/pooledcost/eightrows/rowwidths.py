import json
from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
from pathlib import Path

from rowlimits import BOTH, ONE

TAX = 120


def physical(b):
    lo = (64 * b + 2) // 3
    hi = (64 * b + 64) // 3
    whole = set(range(lo, hi))
    assert len(whole) == 21 - int(b % 3 == 1)
    pieces = []
    rows = {}
    for i in range(1024):
        data = []
        for u in range(11):
            r, j = divmod(16768 + 11 * i + u, 256)
            planes = tuple(t for t in range(3) if (3 * j + t) // 64 == b)
            if planes:
                data.append((r, j, u, planes))
        if not data:
            continue
        (r,) = {item[0] for item in data}
        n = len(data)
        f = sum(j in whole for _, j, _, _ in data)
        js = frozenset(j - lo for _, j, _, _ in data if j in whole)
        groups = tuple(t // 11 for _, _, u, _ in data for t in range(8 * u, 8 * u + 8))
        g = len(set(groups))
        assert g == (8 * n + 10) // 11
        width = 256 * g + 64 * int(g < 8)
        for end in (data, [item for item in data if item[1] in whole]):
            slots = [x[2] for x in end]
            assert slots in (list(range(len(slots))), list(range(11 - len(slots), 11)))
        rows.setdefault(r, []).append((width, f, js))
        pieces.append((width, {j - lo: u for _, j, u, _ in data if j in whole}, data))
    assert len(rows) == 44 and len(pieces) == 128
    assert sum(p[0] for p in pieces) == 195072
    assert max(map(len, rows.values())) == 3
    for r, parts in rows.items():
        assert sum(f for _, f, _ in parts) == len(whole)
        assert set().union(*(s for _, _, s in parts)) == set(range(len(whole)))
    types = Counter(tuple(row) for row in rows.values())
    assert len(types) == 11 and set(types.values()) == {4}
    edge = [p for p in pieces if not p[1]]
    assert all(len(data) == 1 and width == 320 for width, _, data in edge)
    assert len(edge) <= 8
    unreadable = [p for p in edge if 0 not in p[2][0][-1]]
    assert len(unreadable) == 4 * int(b % 3 != 0)
    assert all(p[2][0][2] == 10 for p in unreadable)
    return tuple(types), pieces, len(whole)


@cache
def layout(b, low=False):
    _, pieces, n = physical(b)
    by_row = {}
    if low and b % 3 != 2:
        n += 1
    for width, slots, info in pieces:
        if low and b % 3 != 2:
            slots = dict(slots)
            for r, j, u, planes in info:
                if 0 in planes:
                    slots[j - (64 * b + 2) // 3] = u
        if b % 3 == 2:
            slots = {n - 1 - j: 10 - u for j, u in slots.items()}
        by_row.setdefault(info[0][0], []).append((width, tuple(sorted(slots.items()))))
    counts = Counter(tuple(sorted(p)) for p in by_row.values())
    assert len(counts) == 11 and set(counts.values()) == {4}
    return tuple(sorted(counts)), n


@cache
def ranks(size):
    tables = []
    for flags in product([0, 1], repeat=size):
        active = tuple(i for i, t in enumerate(flags) if t)
        rank = {frozenset(): 0}
        rank.update({frozenset([i]): 2 for i in active})
        pairs = list(combinations(active, 2))
        for p in product(range(3), repeat=len(pairs)):
            for ij, pp in zip(pairs, p):
                rank[frozenset(ij)] = 2 + pp
            totals = (
                range(2 + max(p), 3 + min(sum(p) - max(p), min(p) + 2))
                if len(p) == 3
                else [0]
            )
            for total in totals:
                if total:
                    rank[frozenset(active)] = total
                tables.append((active, rank.copy()))
    return tables


@cache
def gain(slotset, h):
    if not h:
        return 0
    if h == 2:
        return 2048 * len(slotset)
    groups = [t // 11 for u in slotset for t in range(8 * u, 8 * u + 8)]
    return 256 * max(sum((t - j) % 8 < 4 for t in groups) for j in range(8))


def increments(order, rank):
    return tuple(
        rank[frozenset(order[: j + 1])] - rank[frozenset(order[:j])]
        for j in range(len(order))
    )


def score(row, active, rank, covered):
    fresh = {i: tuple(u for j, u in row[i][1] if j not in covered) for i in active}
    H = max(
        sum(gain(fresh[i], h) for i, h in zip(order, increments(order, rank)))
        for order in permutations(i for i in active if fresh[i])
    )
    return max(0, H - TAX)


def remainder(row, active, rank, prior):
    prior = frozenset(prior)
    return min(
        1024 * (r - rank[prior]) + sum(row[i][0] for i in active if i not in t)
        for t, r in rank.items()
        if prior <= t
    )


@cache
def profiles(b):
    rows, n = layout(b)
    raw = []
    for row in rows:
        parts = []
        for index, (active, rank) in enumerate(ranks(len(row))):
            J = frozenset(j for i in active for j, _ in row[i][1])
            parts.append((J, index))
        raw.append(parts)
    sets = tuple(
        sorted({J for parts in raw for J, i in parts}, key=lambda x: tuple(sorted(x)))
    )
    out = []
    for row, parts in zip(rows, raw):
        generated = []
        for J, index in parts:
            active, rank = ranks(len(row))[index]
            d = remainder(row, active, rank, ())
            tests = tuple(score(row, active, rank, t) for t in sets)
            assert max(tests) == tests[0]
            generated.append((index, d, sets.index(J), tests))
        out.append(tuple(generated))
    return rows, n, sets, tuple(out)


@cache
def starts(row, n, L):
    need = []
    assert sorted(j for _, slot in row for j, _ in slot) == list(range(n))
    for i in range(n - L + 1):
        vector = []
        for w, slot in row:
            touched = {u for j, u in slot if i <= j < i + L}
            groups = {t // 11 for u in touched for t in range(8 * u, 8 * u + 8)}
            vector.append(0 if not groups else 1 + int(max(groups) - min(groups) >= 4))
        need.append(tuple(vector))
    return {
        v: sum(
            1 << i
            for i, items in enumerate(need)
            if all(x >= y for x, y in zip(v, items))
        )
        for v in product(range(3), repeat=len(row))
    }


@cache
def plans(row, n, L, index):
    active, rank = ranks(len(row))[index]
    allowed = starts(row, n, L)
    options = set()
    for size in range(len(active) + 1):
        for order in permutations(active, size):
            cost = remainder(row, active, rank, order)
            choices = []
            for h in product(*(range(x + 1) for x in increments(order, rank))):
                delivered = dict(zip(order, h))
                mask = allowed[tuple(delivered.get(i, 0) for i in range(len(row)))]
                choices.append((cost + 1024 * sum(h), mask))
            keep = []
            for d, s in sorted(set(choices), key=lambda t: (-t[0], t[1])):
                if not any(t & s == t for a, t in keep):
                    keep.append((d, s))
            options.add(tuple(keep))
    return tuple(sorted(options))


def clique(options, sets, e):
    choices = []
    for row in options:
        keep = []
        for a, j, t in sorted(set(row), key=lambda p: -p[0]):
            if any(
                sets[k] >= sets[j] and all(u <= v for u, v in zip(s, t))
                for d, k, s in keep
            ):
                continue
            keep.append((a, j, t))
        choices.append(keep)
    best = 0

    def scan(q, c):
        nonlocal best
        if not q:
            best = max(best, c)
            return
        potential = c + sum(opts[0][0] for opts in q)
        if potential <= best:
            return
        q = sorted(q, key=len)
        for a, j, t in q[0]:
            if potential - q[0][0][0] + a <= best:
                break
            scan(
                [
                    [
                        x
                        for x in choices
                        if t[0] + x[2][j] <= e and x[2][0] + t[x[1]] <= e
                    ]
                    for choices in q[1:]
                ],
                c + a,
            )

    scan(choices, 0)
    return 4 * best


def cap(b, e, L=0, z=(), masks=12, native=False):
    rows, n, sets, parts = profiles(b)
    if L and b == 1:
        low, n = layout(b, True)
        keyed = {
            tuple(
                sorted(
                    (w, tuple(pair for pair in items if pair[0] < n - 1))
                    for w, items in row
                )
            ): row
            for row in low
        }
        assert set(keyed) == set(rows)
        rows = [keyed[row] for row in rows]
        for row in rows:
            assert tuple(
                sorted(
                    (w, tuple(pair for pair in items if pair[0] < n - 1))
                    for w, items in row
                )
            ) == tuple(
                (w, tuple(pair for pair in items if pair[0] < n - 1))
                for w, items in row
            )
    if native:
        rows = tuple(tuple((w - 64 * (w < 2048), s) for w, s in row) for row in rows)
    if L:
        assert len(z) == n - L + 1 and all(type(x) == int and x >= 0 for x in z)

    @cache
    def rebate(mask):
        return sum(v for i, v in enumerate(z) if mask >> i & 1)

    data = []
    for row, part in zip(rows, parts):
        opts = []
        for i, d, j, t in part:
            if t[0] > e:
                continue
            if native and not L:
                d = remainder(row, *ranks(len(row))[i], ())
            if L:
                d = min(
                    max(c - rebate(s) for c, s in choice)
                    for choice in plans(row, n, L, i)
                )
            opts.append((d, j, t))
        data.append(opts)
    return (masks - 1) * sum(z) + clique(data, sets, e)


def thresholds(b):
    _, n, _, parts = profiles(b)
    tests = {(j, t) for part in parts for i, d, j, t in part}
    return sorted(
        {1928}
        | {
            t[0] + s[j]
            for j, t in tests
            for k, s in tests
            if 1928 <= t[0] + s[j] <= 2048 * n
        }
    )


def verify_interval(b, e, mode, low, high, adjust, options):
    gains = ONE if mode == 2 else BOTH
    native = mode == 0
    masks = 8 if mode == 2 else 12
    want = min(high, cap(b, e, native=native))
    reach = max(low - 1, 3 * (e - adjust) - 1)
    if reach >= want:
        return 0
    for l, (k, j, T) in gains.items():
        if 3 * (e + k + 1 - adjust) - 1 <= reach:
            continue
        if any(
            cap(b, e, l, z, masks, native) <= reach for z in options.get(str(l), ())
        ):
            reach = 3 * (e + k + 1 - adjust) - 1
            if reach >= want:
                return l
    raise AssertionError((b, e, mode, low, high, adjust, reach, want))


def check():
    assert TAX == 120
    for b in (0, 1, 2, 3, 4, 5, 10, 11):
        assert layout(b) == layout(int(b % 3 == 1))
        if b % 3 == 1:
            assert layout(b, True) == layout(1, True)
        pieces = physical(b)[1]
        assert sum(w - 64 * (w < 2048) for w, s, d in pieces) == 190464
        print(
            "block",
            b,
            "complete slots",
            layout(b)[1],
            "edge labels",
            sum(not s for w, s, d in pieces),
        )
    for b in (2, 5, 11):
        last = [i for i in range(1024) if (16768 + 11 * i + 10) % 256 == 64 * b // 3]
        assert len(last) == 4
        for i in last:
            assert all(
                (64 * (b - 1) + 2) // 3 <= (16768 + 11 * i + u) % 256 < 64 * b // 3
                for u in range(10)
            )
        first = {
            i
            for i in range(1024)
            if any(
                3 * ((16768 + 11 * i + u) % 256) + t in range(64 * (b - 1), 64 * b)
                for u in range(11)
                for t in range(3)
            )
        }
        assert set(last) <= first
        assert all((16768 + 11 * i + 10) % 256 != 64 * (b - 1) // 3 for i in last)
    for b in (0, 1):
        options = json.loads(Path(__file__).with_name(f"weights{b}.json").read_text())
        for mode, low, high, adjust in [
            (0, 0, 190464, 0),
            (1, 0, 168999, 0),
            (1, 169000, 174599, -250),
            (1, 174600, 195072, 0),
            (2, 0, 168999, 0),
            (2, 169000, 174599, 500),
            (2, 174600, 195072, 0),
        ]:
            counts = Counter(
                verify_interval(b, e, mode, low, high, adjust, options)
                for e in thresholds(b)
            )
            print(
                "kind",
                b,
                "mode",
                mode,
                "dimension",
                low,
                high,
                "adjust",
                adjust,
                "levels",
                sum(counts.values()),
                "last lengths",
                sorted(counts.items()),
                flush=True,
            )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError()
    check()
