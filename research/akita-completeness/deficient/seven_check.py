from collections import Counter
from functools import cache, lru_cache
from itertools import combinations, product

from check import columns, exposure_data, maxcost, profiles, source


def strong(n, e, onlyends=False):
    k = 4 * (e if onlyends else 2 * n - e)
    m = (0, 10, 17)[e]
    inc = list(product(range(1 if onlyends else n - e + 1), range(e + 1)))
    for (f, u), (g, v) in product(inc, repeat=2):
        if (f, u) > (g, v) or (not onlyends and f + g == 0):
            continue
        j = f + u
        l = g + v
        d = f + g + max(u, v)
        if not 0 < d < 2 * n - e:
            continue
        a, b = 4 * d - j, 4 * d - l
        eps = 4 * (e - max(u, v))

        def old(p, i, j):
            return m + (i + j) * (k - p + n - i - j) - (n - e - i) * j

        A, B = old(a, f, u), old(b, g, v)
        for r in range(a + b, min(422, 3 * (A + B) // (32 - 3 * n)) + 1):
            for x in range(
                max(a, -((3 * A - 16 * r) // (3 * n))),
                r - max(b, -((3 * B - 16 * r) // (3 * n))) + 1,
            ):
                y = r - x
                o = min(x - a, y - b)
                H = k + o
                I = min(H, x if not f else H, y if not g else H)
                J = min(H, x + f + u + (eps if u else 0), y + g + v + (eps if v else 0))

                def cost(p, i, j, I=I, J=J):
                    return (
                        i * I
                        + (n - e - i) * min(I, p + i)
                        + j * J
                        + (e - j) * min(J, p + i + j)
                        + m
                    )

                if 16 * r > 3 * min(cost(x, f, u), cost(y, g, v)):
                    continue
                yield r, f, u, g, v, x, y, o, H, I, J


def prune_H(rows, need, K, allowed, o, required):
    while True:
        if len(allowed) < required:
            return []
        byrow = {
            h: [(i, a[h] - K) for i, a in enumerate(allowed) if h in a] for h in rows
        }
        if any(not byrow[h] for h in need):
            return []
        support = {
            h: set().union(*(s for i, s in fragments)) for h, fragments in byrow.items()
        }

        def check(i, a, byrow=byrow, support=support):
            parts = [s - K for s in a.values()]
            for h in rows:
                if h not in a:
                    continue
                if len(a[h] - K) + max(len(t - support[h]) for t in parts) > o:
                    return False
                req = a[h] - K
                for j in need:
                    if not any(
                        len(req) + len(t - support[h]) <= o for _, t in byrow[j]
                    ):
                        return False
            for h in rows:
                acc = byrow[h]
                while True:
                    if h in need and not acc:
                        return False
                    sites = set().union(*(s for _, s in acc))
                    limit = o - max(len(t - sites) for t in parts)
                    new = [(j, s) for j, s in acc if len(s) <= limit]
                    if len(new) == len(acc):
                        break
                    if i in {j for j, _ in acc} and i not in {j for j, _ in new}:
                        return False
                    acc = new
            return True

        new = [a for i, a in enumerate(allowed) if check(i, a)]
        if len(new) == len(allowed):
            return allowed
        allowed = new


@cache
def filtered(n, e, o, mid):
    result = []
    for m, inner, end, rows, need, K, labels in profiles(n, e, False, o, mid):
        allowed = prune_H(rows, need, K, labels, o, 1) if o and o < 11 else labels
        if not allowed:
            continue
        sites = [set().union(*(p[h] for p in allowed if h in p)) for h in rows]
        missing = 11 * len(allowed) - sum(map(len, sites))
        sizes = [min(len(s), o + len(s & K)) for s in sites]
        widths = tuple(sorted(sizes[: n - e], reverse=True))
        tails = tuple(sorted(sizes[n - e :], reverse=True))
        data = exposure_data(rows, K, allowed, o)
        result.append((missing, widths, tails, rows, need, K, allowed, data))
    return tuple(result)


def trials(n, e):
    for r, f, u, g, v, x, y, o, H, I, J in strong(n, e):
        for m, mid, end, rows, need, K, allowed, data in filtered(n, e, o, min(I, 11)):
            if len(allowed) < max(x, y):
                continue

            def cap(p, i, j, I=I, J=J, end=end, m=m, mid=mid):
                return m + maxcost(mid, i, I, p + i) + maxcost(end, j, J, p + i + j)

            if 16 * r > 3 * min(cap(x, f, u), cap(y, g, v)):
                continue
            yield (
                0,
                e,
                (r, f, u, g, v, x, y, o, H, I, J, data),
                rows,
                need,
                K,
                allowed,
            )


@lru_cache(70000)
def passes(table, e, X, F, U, H, I, J, rank, top, both, forced, zero, whole):
    n = len(table)
    full = (1 << n) - 1
    inner = full if whole else (1 << (n - e)) - 1
    rows = [(mask, {a: (b, c, d) for a, b, c, d in opts}) for mask, opts in table]

    @cache
    def can(previous, k, budget):
        if budget <= 0:
            return False
        if previous == full:
            return True
        last = previous & inner == inner
        pool = full if last else inner
        needed = (F + U if last or whole else F) - k
        remaining = previous ^ pool
        rest = remaining.bit_count()
        for i, (mask, opts) in enumerate(rows):
            bit = 1 << i
            if not (remaining & bit):
                continue
            width, missing, loss = opts[mask & previous]
            cap = min(width, H if whole else J if last else I)
            if not (both & bit):
                cap = min(cap, rank, top - loss)
            gain = (cap + missing) // 11
            dep = (min(cap, X + k, X + F + U - loss) + missing) // 11
            nxt = previous | bit
            if needed and not (zero & bit) and not can(nxt, k + 1, budget - gain):
                continue
            if (
                needed < rest
                and (k or not (forced & bit))
                and not can(nxt, k, budget - dep)
            ):
                continue
            return True
        return False

    result = not can(0, 0, rank)
    can.cache_clear()
    return result


@lru_cache(30000)
def source_table(data, o):
    table = []
    for entries in data:
        neighbors = sorted({m for m, _, _ in entries if m})
        cells = []
        for m in range(1 << len(neighbors)):
            prev = sum(bit for i, bit in enumerate(neighbors) if m >> i & 1)
            pieces = [(a, b) for tag, a, b in entries if not tag & prev]
            length = sum(a for a, b in pieces)
            width = min(length, o + sum(b for a, b in pieces))
            cells.append((prev, width, 11 * len(pieces) - length, 0))
        table.append((sum(neighbors), tuple(cells)))
    return tuple(table)


def pruned(n, e):
    for record in trials(n, e):
        _ix, e, row, _rows, _need, _K, _allowed = record
        _r, f, u, g, v, x, y, o, H, I, J, data = row
        p = max(x, y)
        top = max(x + f + u, y + g + v)
        table = source_table(data, o)

        def valid(table, both, forced, zero, X, F, U, H=H, I=I, J=J, e=e, p=p, top=top):
            return all(
                passes(table, e, X, F, U, H, I, J, p, top, both, forced, zero, whole)
                for whole in range(1 + (e > 0))
            )

        if not all(
            valid(table, (1 << n) - 1, 0, 0, *args) for args in ((x, f, u), (y, g, v))
        ):
            continue
        yield record


@lru_cache(200000)
def known_data(base, both):
    return tuple(
        (
            mask,
            tuple(
                (
                    prev,
                    width,
                    miss,
                    max(
                        (val for j, val in enumerate(loss) if both >> j & 1), default=0
                    ),
                )
                for prev, width, miss, loss in cells
            ),
        )
        for mask, cells in base
    )


def initial(record):
    _ix, _e, row, rows, _need, K, allowed = record
    _r, _f, _u, _g, _v, _x, _y, o, _H, _I, _J, _data = row
    rowsets = [columns((h,), min(K) // 64) for h in rows]
    coords = []
    for i, h in enumerate(rows):
        parts = [a for a in allowed if h in a]
        neighbors = [
            j for j, d in enumerate(rows) if j != i and any(d in a for a in parts)
        ]
        cells = []
        for m in range(1 << len(neighbors)):
            prev = sum(1 << j for k, j in enumerate(neighbors) if m >> k & 1)
            labs = [
                a[h]
                for a in parts
                if not any(prev >> j & 1 and rows[j] in a for j in neighbors)
            ]
            S = set().union(*labs)
            lost = tuple(len(g - S) for g in rowsets)
            cells.append(
                (prev, min(len(S), len(S & K) + o), 11 * len(labs) - len(S), lost)
            )
        coords.append((sum(1 << j for j in neighbors), tuple(cells)))
    return tuple(coords)


def classifications(record):
    _ix, e, row, rows, need, _K, allowed = record
    _r, f, u, g, v, x, y, o, H, I, J, data = row
    n = len(rows)
    limit = (1 << n) - 1
    p = max(x, y)
    top = max(x + f + u, y + g + v)
    base = initial(record)
    assert source_table(data, o) == known_data(base, 0)
    for both in range(limit + 1):
        if p < 11 and any(
            i in need
            and not (both >> j & 1)
            and all(len(a[i]) > p for a in allowed if i in a)
            for j, i in enumerate(rows)
        ):
            continue
        table = known_data(base, both)

        def valid(X, F, U, forced, zero, both=both, table=table):
            return all(
                passes(table, e, X, F, U, H, I, J, p, top, both, forced, zero, whole)
                for whole in range(1 + (e > 0))
            )

        zero = 0
        while valid(x, f, u, both, zero) and valid(y, g, v, both, zero):
            old = zero
            for i in range(n):
                bit = 1 << i
                if (both | zero) & bit:
                    continue
                if not valid(x, f, u, both | bit, zero) and not valid(
                    y, g, v, both | bit, zero
                ):
                    zero |= bit
            if old == zero:
                yield both, zero
                break


def filter_labels(record, both, zero):
    _index, _e, row, rows, need, K, labels = record
    _r, f, u, g, v, x, y, o, _H, _I, _J, _data = row
    band = min(K) // 64
    fixed = {h for j, h in enumerate(rows) if zero >> j & 1}
    positions = {h: columns((h,), band) for h in rows}
    R = K - set().union(*(positions[i] for i in fixed))
    if len(R) < 4 * (f + g + max(u, v)):
        return []
    p = min(x, y)
    labels = [
        a
        for a in labels
        if all(
            (len(a[h]) <= max(x, y) or both >> j & 1)
            and (h not in fixed or (len(a[h]) <= p and len(a[h] - R) <= o))
            for j, h in enumerate(rows)
            if h in a
        )
    ]
    if not labels:
        return []
    while True:
        if len(labels) < max(x, y):
            return []
        poss = {i: [a[i] for a in labels if i in a] for i in rows}
        if any(not poss[i] for i in need):
            return []
        S = {i: set().union(*poss[i]) for i in rows}

        def feasible(T, poss=poss):
            for i in fixed & need:
                possible = poss[i]
                while True:
                    if not possible:
                        return False
                    si = set().union(*possible)
                    base = p - len(T - si)
                    rest = o - len(T - R - si)
                    new = [q for q in possible if len(q) <= base and len(q - R) <= rest]
                    if len(new) == len(possible):
                        break
                    possible = new
            return True

        def possible_i(q, i, S=S, poss=poss):
            for j in fixed & need:
                if not any(
                    len(q) + len(t - S[i]) <= p and len(q - R) + len(t - S[i] - R) <= o
                    for t in poss[j]
                ):
                    return False
            return True

        remain = [
            a
            for a in labels
            if all(feasible(t) and possible_i(t, i) for i, t in a.items() if i in fixed)
        ]
        if len(remain) == len(labels):
            break
        labels = remain
    return labels


def packings(record, both, zero, allowed):
    _index, _e, row, rows, need, K, _labels = record
    _r, f, u, g, v, x, y, o, H, _I, _J, _data = row
    n = len(rows)
    band = min(K) // 64
    pos = {h: i for i, h in enumerate(rows)}
    groups = [columns((h,), band) for h in rows]
    V = K - set().union(*(g for i, g in enumerate(groups) if zero >> i & 1))
    parts = [tuple(a[h] for a in allowed if h in a) for h in rows]
    fixed = [i for i in range(n) if zero >> i & 1 and rows[i] in need]

    def loss(S):
        a = max((len(g - S) for i, g in enumerate(groups) if both >> i & 1), default=0)
        b = max((min(len(t - S) for t in parts[i]) for i in fixed), default=0)
        return max(a, b)

    def cap(anchors, X, F, U):
        A = {rows[i] for i in range(n) if anchors >> i & 1}
        P = X + F + U
        linear = [set().union(*(a[h] for a in allowed if h in a)) for h in rows]
        support = [
            set().union(*(a[h] for a in allowed if h in a and a.keys().isdisjoint(A)))
            for h in rows
        ]
        bounds = [
            (
                min(max(x, y), max(x + f + u, y + g + v) - loss(S))
                if not (both >> i & 1)
                else H
            )
            for i, S in enumerate(linear)
        ]
        residual = [P - loss(S) for S in support]
        complete = [[] for _ in rows]
        splits = []
        for label in allowed:
            if len(label) > 1:
                splits.append(label)
            else:
                h, t = next(iter(label.items()))
                col = V if zero >> pos[h] & 1 else K
                complete[pos[h]].append((len(t), len(t - col)))

        def best_single(i, slots, out):
            values = complete[i]
            cuts = [p for p in values if p[0] < 11]
            full = sorted(l for t, l in values if t == 11)
            best = 0
            for cut in [(0, 0)] + cuts:
                used = cut[0]
                expense = cut[1]
                if used > slots or expense > out:
                    continue
                k = int(used > 0)
                for v in full:
                    used += 11
                    expense += v
                    if used > slots or expense > out:
                        break
                    k += 1
                best = max(best, k)
            return best

        byrow = [[] for _ in rows]
        for j, a in enumerate(splits):
            for h, t in a.items():
                i = pos[h]
                col = V if zero >> i & 1 else K
                byrow[i].append(
                    (j, len(t), len(t - col), len(t) if a.keys().isdisjoint(A) else 0)
                )
        tab = []
        for i, b in enumerate(byrow):
            opts = {}
            for k in range(1 << len(b)):
                selected = [a for j, a in enumerate(b) if k >> j & 1]
                used = sum(t for _, t, _, _ in selected)
                off = sum(l for _, _, l, _ in selected)
                beta = sum(r for _, _, _, r in selected)
                slots = bounds[i] - used
                if not (anchors >> i & 1):
                    slots = min(slots, residual[i] - beta)
                key = sum(1 << j for j, *_ in selected)
                opts[key] = (
                    -1000 if off > o or slots < 0 else best_single(i, slots, o - off)
                )
            tab.append((sum(1 << a[0] for a in b), opts))
        return max(
            s.bit_count() + sum(arr[s & m] for m, arr in tab)
            for s in range(1 << len(splits))
        )

    for X, F, U in [(x, f, u), (y, g, v)]:
        possible = []
        for comb in combinations([j for j in range(n) if not (zero >> j & 1)], F + U):
            mask = sum(1 << j for j in comb)
            if cap(mask, X, F, U) >= max(x, y):
                possible.append(mask)
        if not possible:
            return None
        covered = 0
        for mask in possible:
            covered |= mask
        if covered & both != both:
            return None
    return True


def finish(n, e):
    counts = Counter()
    left = []
    for record in pruned(n, e):
        counts["preliminary"] += 1
        _ix, e, row, rows, need, K, _full = record
        _r, _f, _u, _g, _v, x, y, o, _H, _I, _J, _data = row
        for both, zero in classifications(record):
            counts["statuses"] += 1
            allowed = filter_labels(record, both, zero)
            if not allowed:
                continue
            counts["pruned"] += 1
            if max(x, y) <= 11 and all(len(a) == 1 for a in allowed):
                complete = sum(
                    1
                    for j, h in enumerate(rows)
                    if h in need
                    and not both >> j & 1
                    and all(len(a[h]) == 11 for a in allowed if h in a)
                )
                if complete > 2:
                    continue
            if not packings(record, both, zero, allowed):
                continue
            counts["packed"] += 1
            actual = prune_H(rows, need, K, allowed, o, max(x, y))
            if actual and packings(record, both, zero, actual):
                left.append((record, both, zero, actual))
    return counts, left


def last_case(record, both, zero, allowed):
    _, e, row, rows, need, _K, _ = record
    _r, f, u, g, v, x, y, _o, _H, _I, _J, _ = row
    assert e == 0 and rows == tuple(range(1, 8)) and set(rows) == need
    assert (x, y, f, u, g, v) == (22, 22, 2, 0, 2, 0)
    assert both | zero == 127 and both & zero == 0 and both.bit_count() == 4
    fixed = [h for j, h in enumerate(rows) if zero >> j & 1]
    varying = [h for j, h in enumerate(rows) if both >> j & 1]
    assert len(fixed) == 3
    assert all(len(p[h]) == 11 for h in fixed for p in allowed if h in p)
    assert all(any(h in p for p in allowed) for h in rows)
    lengths = [sum(h in a for a in allowed) for h in varying]
    assert min(lengths) <= 6 and max(lengths) <= 7
    assert all(sum(map(len, p.values())) == 11 for p in allowed)
    assert 2 + 1 + 1 + min(lengths) + max(lengths) + 2 * (x + f) // 11 < x
    print("fixed rows", fixed, "varying rows", varying, "label bounds", lengths)


if __name__ == "__main__":
    for block in range(23, 29):
        for p in source(block):
            assert len(p) <= 2 and sum(map(len, p.values())) <= 11
        for h in range(9):
            assert (
                sum(h in p and sum(map(len, p.values())) < 11 for p in source(block))
                <= 1
            )
    kept = []
    for e in range(3):
        counts, left = finish(7, e)
        print("endpoints", e, dict(counts), "last cases", len(left))
        kept.extend(left)
    assert len(kept) == 2
    for entry in kept:
        last_case(*entry)
    print("no seven-row case survives")
