from functools import cache
from math import factorial

from fourbands import required, single, upper, weak

assert __debug__


def layout(row):
    start = 256 * (4 + 8 * (row - 16)) - 16768
    assert max(0, start) % 11 + (-start - 2304) % 11 <= 17
    rows = []
    for i in range(9):
        begin = start + i * 256
        rows.append([g // 11 for g in range(max(0, begin), begin + 256)])
    for mask in range(512):
        for indices, outside in ((range(9), 17), (range(1, 8), 20)):
            selected = {g for i in indices if mask >> i & 1 for g in rows[i]}
            unused = [i for i in indices if not (mask >> i & 1)]
            if not unused:
                continue
            missing = [g for i in unused for g in rows[i] if g not in selected]
            assert 11 * len(set(missing)) - len(missing) <= outside
            assert sum(11 * len(set(rows[i]) - selected) for i in unused) - len(
                missing
            ) <= (11 * (len(unused) - 1) + outside)
    inside = [g for i in range(1, 8) for g in rows[i]]
    sparse = {g for r in rows for g in r if inside.count(g) <= 1}
    assert len(sparse & set(inside)) <= 1
    assert sum(bool(set(r) & sparse) for r in rows[1:8]) <= 1


def stuck(n, j, p, a, outside):
    if not n:
        return 0
    t = n * (p + 2 * j) - a
    d = (3072 * (t + 2 * ((n - 1) * 11 + outside)) + 499 * n) // (32767 - 3072)
    return (3072 * (t + d + 2 * outside) + 499) // 32767


@cache
def stopped(h, a, loss, first, extra):
    result = 0
    for m in range(1, 8):
        for e in range(3):
            k = m + e
            if not k + 1 <= h <= k + m:
                continue
            for p in range(loss + 1):
                cap = first
                for j in range(1, m):
                    cap += min(first, 50 if j < h - k else 4 + weak(min(p, cap), j))
                if p > cap:
                    continue
                if h == 2 and p == 50:
                    assert 6 * 2 + 2 * (single(p, 1) + 4) < a
                    continue
                early = single(p, m)
                total = cap + 50 * e
                final = min(loss, p + 50 * e)
                last = single(final, k)
                r = 2 * (10 - k)
                limit = total + (7 - m) * early + (2 - e) * last + r
                if e == 2:
                    private = (6144 * ((a + loss) // 2 + 8) + 499) // 32767
                    limit = min(limit, cap + 50 + (7 - m) * early + r + 4 + private)
                middle = cap + stuck(7 - m, m, p, 0, 20)
                limit = min(
                    limit,
                    total + stuck(9 - k, k, final, max(0, a + final - total), 17),
                    middle + 50 * e + (2 - e) * (last + 4),
                    middle + extra,
                )
                if limit - p >= a:
                    result = max(result, limit)
    return result


def middle(p, z):
    return 50 * z + 4 + (6144 * (p + z) * (7 - z) + 499) // 32767


def intersection(t, k):
    return 256 if not k else min(256, t + 64, t * k // (k - 1) if k > 1 else 256)


def edge_cost(t):
    return min(100, 4 + (12288 * t + 499) // 32767)


def split_bounds(total, loss, x, y, u, v, high):
    for i in range(required(total, x), loss - required(total, y) + 1):
        j = loss - i
        mid = min(middle(i, x - u), middle(j, y - v))
        t = 256
        if high == 4:
            t = max(
                min(intersection(i + x - u, k), intersection(j + y - v, 4 - k))
                for k in range(5)
            )
        if not u:
            t = min(t, i + x)
        if not v:
            t = min(t, j + y)
        yield mid, edge_cost(t)


def ordinary():
    survivors = set()
    for x in range(10):
        for y in range(x + 1):
            for u in range(max(0, x - 7), min(2, x) + 1):
                for v in range(max(0, y - 7), min(2, y) + 1):
                    h0 = x + y - min(u, v)
                    for total in range(1, 423):
                        needed = required(total, x) + required(total, y)
                        for high in range(5):
                            for h in range(2, 17):
                                a = 8 * (6 - high) * max(h, h0)
                                loss = total - a
                                if loss < needed or loss + x + y < 8 * h0 * high:
                                    continue
                                first = 50
                                if min(x - u, y - v) == 0:
                                    first = min(first, 4 + (6144 * loss + 499) // 32767)
                                if total > upper(first, h):
                                    continue
                                splits = list(
                                    split_bounds(total, loss, x, y, u, v, high)
                                )
                                if total > max(m + b for m, b in splits):
                                    continue
                                if total > stopped(
                                    h, a, loss, first, max(b for m, b in splits)
                                ):
                                    continue
                                assert (h, x, y, u, v, high) == (3, 2, 2, 1, 1, 3)
                                survivors.add(total)
                                for i in range(loss + 1):
                                    mid = min(middle(i, 1), middle(loss - i, 1))
                                    assert mid + edge_cost(total - i + 1) < total
                                assert total + 4 < 6 * 26
    assert survivors
    print("Remaining totals", sorted(survivors))


def sparse():
    for total in range(16, 97):
        for a in range(16, total + 1):
            p = total - a
            if total >= 60:
                assert 32767 * (total - 50) - 6144 * (48 + 2) >= 500
            elif total >= 54:
                assert 32767 * (total - 50) - 6144 * (p // 2 + 2) >= 500 or a < 32
                if a < 32:
                    assert 32767 * (total - 50) - 6144 * (p // 2 + 1) >= 500
                    assert 6 - a // 16 >= 5
                else:
                    assert 10 - a // 16 - (p + 2) // 8 >= 5
            elif total <= 45:
                assert 32767 * (a // 2 - 4) - 6144 * (p // 2) >= 500
                assert 10 - a // 8 - (p + 2) // 8 >= 5
            else:
                assert 32767 * (total - 6) - 12288 * 49 >= 500
                assert 10 - a // 16 - (p + 4) // 16 >= 5
                assert 10 - a // 10 - (p + 2) // 10 >= 5


for row in range(23, 29):
    layout(row)
ordinary()
sparse()
for d, words in ((9, 2048 - 689), (25, 4096 - 689)):
    cost = max(4096 * d + 2049, 8192 * (d // 2) + 4096)
    assert words * 32 - 1 - cost >= 400
assert factorial(9) * 2**9 * 10 < 2**31
assert 6 * (512 * 512 * 64 + 1024) < 2**28
assert 6 * 2**10 < 2**13
print("five joint bands on each row")
