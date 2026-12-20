from functools import cache
from itertools import combinations, product

Q = 2**32 - 99
N = 256
base = 6 * 2560 + 1024 * 256 * 11 // 2048
assert base == 16768


@cache
def source(block):
    first = block * 8 - 124
    parts = {}
    for i in range(9):
        for column in range(N):
            location = (first + i) * N + column
            if location < base:
                continue
            image = (location - base) // 11
            assert image < 1024
            parts.setdefault(image, {}).setdefault(i, set()).add(column)
    return tuple(parts.values())


def all_masks(n, e):
    for middle in combinations(range(1, 8), n - e):
        for ends in combinations((0, 8), e):
            yield middle + ends


def columns(rows, band):
    return (
        set().union(*(set(range(max(0, 8 * i - 4), min(64, 8 * i + 4))) for i in rows))
        if not band
        else {i + 64 * band for i in columns(rows, 0)}
    )


@cache
def masks(n, e, onlyends):
    result = []
    for rows in all_masks(n, e):
        for block in range(23, 29):
            need = {i for i in rows if block * 8 - 124 + i > 65}
            parts = [p for p in source(block) if all(i in rows for i in p)]
            for band in range(4):
                target = columns(rows[n - e :] if onlyends else rows, band)
                ranges = [
                    (
                        max(len(s - target) for s in p.values()),
                        max((len(s) for i, s in p.items() if 0 < i < 8), default=0),
                        p,
                    )
                    for p in parts
                ]
                result.append((rows, need, target, ranges))
    return result


@cache
def profiles(n, e, onlyends, o, interior):
    result = []
    for rows, need, K, ranges in masks(n, e, onlyends):
        allowed = [p for off, mid, p in ranges if off <= o and mid <= interior]
        slots = [set().union(*(p[i] for p in allowed if i in p)) for i in rows]
        if any(i in need and not s for i, s in zip(rows, slots)):
            continue
        m = 11 * len(allowed) - sum(map(len, slots))
        widths = [min(len(s), o + len(s & K)) for s in slots]
        middle = tuple(sorted(widths[: n - e], reverse=True))
        ends = tuple(sorted(widths[n - e :], reverse=True))
        result.append((m, middle, ends, rows, need, K, allowed))
    return result


def all_ranks(n, e, onlyends):
    m = (0, 10, 17)[e]
    width = 4 * e if onlyends else 4 * (2 * n - e)
    increments = list(product(range(1 if onlyends else n - e + 1), range(e + 1)))
    for (f, u), (g, v) in product(increments, repeat=2):
        if (f, u) > (g, v) or (not onlyends and f + g == 0):
            continue
        t = f + g + u + v
        d = f + g + max(u, v)
        if not d or d >= 2 * n - e:
            continue
        w = 8 * d - t
        for a in range(max(0, w - width + g + v), min(w, width - f - u) + 1):
            b = w - a

            def extra(p, j, k):
                return m + (j + k) * (width - p + n - j - k) - (n - e - j) * k

            plus = extra(a, f, u)
            minus = extra(b, g, v)
            maxr = 3 * (plus + minus) // (32 - 3 * n)
            for r in range(w, min(maxr, 422) + 1):

                def required(cost, p, r=r):
                    return max(1, p, -((3 * cost - 16 * r) // (3 * n)))

                for x in range(required(plus, a), r - required(minus, b) + 1):
                    y = r - x
                    o = min(x - a, y - b)
                    H = width + o
                    I = min(x if f == 0 else H, y if g == 0 else H)
                    J = min(x + f if u == 0 else H, y + g if v == 0 else H)
                    if not onlyends:
                        W = 8 * max(u, v) - u - v
                        E = 4 * e
                        best = -1
                        for A in range(
                            max(0, W - min(y + g, E - v)), min(x + f, E - u, W) + 1
                        ):
                            B = W - A
                            best = max(best, min(x + f + E - A, y + g + E - B))
                        J = min(J, best)
                    if J < 0:
                        continue
                    yield r, f, u, g, v, x, y, o, H, I, J


def maxcost(widths, basis, first, nextcap):
    return sum(
        min(c, first) if j < basis else min(c, first, nextcap)
        for j, c in enumerate(widths)
    )


def support_loss(rows, need, K, allowed, r, x, y, o, H):
    while True:
        slots = [set().union(*(p[i] for p in allowed if i in p)) for i in rows]
        if any(i in need and not s for i, s in zip(rows, slots)):
            return False
        m = 11 * len(allowed) - sum(map(len, slots))
        if len(allowed) < max(x, y):
            return False

        def viable(T, m=m, slots=slots):
            cap = m
            for i, s in zip(rows, slots):
                space = H if i in (0, 8) else min(x, y)
                cap += min(len(s), o + len(s & K), space - len(T - s))
            return 3 * cap >= 16 * r

        if not viable(set()):
            return False
        remain = [
            p for p in allowed if all(viable(s) for i, s in p.items() if 0 < i < 8)
        ]
        if len(remain) == len(allowed):
            return True
        allowed = remain


def exposure_data(rows, K, allowed, o):
    pos = {i: 1 << j for j, i in enumerate(rows)}
    result = []
    for i in rows:
        pieces = tuple(
            (sum(pos[k] for k in p if k != i), len(p[i]), len(p[i] & K))
            for p in allowed
            if i in p
        )
        result.append(pieces)
    return tuple(result)


@cache
def sequential(data, o, e, x, f, u, H, I, J, whole):
    n = len(data)
    full = (1 << n) - 1
    inner = full if whole else (1 << (n - e)) - 1

    @cache
    def solve(previous, k):
        if previous == full:
            return 0
        end = (previous & inner) == inner
        pool = full if end else inner
        needed = (f + u if end or whole else f) - k
        remaining = pool ^ previous
        worst = 10000
        for i, entries in enumerate(data):
            bit = 1 << i
            if not (remaining & bit):
                continue
            num = slots = inside = 0
            for touched, length, insideK in entries:
                if touched & previous:
                    continue
                num += 1
                slots += length
                inside += insideK
            missing = 11 * num - slots
            cap = min(slots, o + inside, H if whole else J if end else I)
            nextmask = previous | bit
            options = []
            if needed:
                options.append(3 * (cap + missing) // 16 + solve(nextmask, k + 1))
            if needed < remaining.bit_count():
                options.append(
                    3 * (min(x + k, cap) + missing) // 16 + solve(nextmask, k)
                )
            worst = min(worst, max(options))
        return worst

    out = solve(0, 0)
    solve.cache_clear()
    return out


def test(n, e, onlyends):
    total = coarse = final = 0
    seen = set()
    for r, f, u, g, v, x, y, o, H, I, J in all_ranks(n, e, onlyends):
        total += 1
        for m, mid, end, rows, need, K, allowed in profiles(
            n, e, onlyends, o, min(11, I)
        ):
            if len(allowed) < max(x, y):
                continue

            def cap(p, i, j, I=I, J=J, end=end, m=m, mid=mid):
                return m + maxcost(mid, i, I, p + i) + maxcost(end, j, J, p + i + j)

            if 16 * r > 3 * min(cap(x, f, u), cap(y, g, v)):
                continue
            coarse += 1
            if onlyends:
                assert not support_loss(rows, need, K, allowed, r, x, y, o, H)
                continue
            data = exposure_data(rows, K, allowed, o)
            if (
                min(
                    sequential(data, o, e, p, i, j, H, I, J, whole)
                    for p, i, j in [(x, f, u), (y, g, v)]
                    for whole in range(1 + (e > 0))
                )
                < r
            ):
                continue
            final += 1
            seen.add((r, f, u, g, v))
            assert e == 1 and r >= 14 and (f, g, u, v) == (1, 1, 0, 0)
            assert o == 0 and min(mid) <= 33 and min(x, y) <= 7 and m <= 10
            assert all(len(p) == 1 for p in allowed)
            assert all(i in need for i in rows[: n - e])
            assert J <= 8
            assert (
                2 * (min(mid) // 11) + (n - e - 1) * (3 * J // 16) + 3 * (J + m) // 16
                < r
            )
    print("fixed" if onlyends else "varying", n, e, total, coarse, final, sorted(seen))


if __name__ == "__main__":
    assert Q ** (1024 * 422) > 1 << (32768 * 422 - 1)
    assert (8**20480 << 4095) < Q**2048
    for block in range(23, 29):
        parts = source(block)
        assert len(parts) <= 211
        omitted = [11 - sum(map(len, p.values())) for p in parts]
        assert sum(omitted) == (6 if block <= 26 else 17)
        assert max(omitted) <= 10
        assert all(not m or p.keys() <= {0, 8} for p, m in zip(parts, omitted))
    for e in range(3):
        test(6, e, False)
    for n in range(6, 10):
        for e in range(max(1, n - 7), 3):
            test(n, e, True)
    print("all six-row and fixed-interior cases excluded")
