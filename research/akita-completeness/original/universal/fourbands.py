from functools import cache

assert __debug__
q = 2**32 - 99
assert q**1024 > 2**32767


def geometry(row):
    start = 256 * (4 + 8 * (row - 16)) - 16768
    assert 0 <= start + 2304 <= 1024 * 11

    def inside(g, i, j):
        return sum(start + 256 * i <= 11 * g + t < start + 256 * j for t in range(11))

    union = {g for g in range(1024) if inside(g, 0, 9)}
    assert len(union) <= 211
    assert sum(inside(g, 0, 9) < 11 for g in union) <= 2
    touched = [{g for g in union if inside(g, i, i + 1)} for i in range(9)]
    whole = [{g for g in a if inside(g, i, i + 1) == 11} for i, a in enumerate(touched)]
    for a, w in zip(touched, whole):
        assert len(a) <= 25 and len(a - w) <= 2
    for b in range(1, 512):
        covered = set.union(*(touched[i] if b >> i & 1 else whole[i] for i in range(9)))
        assert len(union - covered) <= 10 - b.bit_count()
    sparse = {g for g in union if inside(g, 1, 8) <= 1}
    assert len(sparse) <= 48
    assert sparse <= touched[0] | touched[8]
    assert min(len(sparse - whole[i]) for i in (0, 8)) <= 25
    if row == 23:
        assert len(sparse) <= 23
    if row != 23:
        assert all(len(a & sparse) <= 24 for a in touched)


def single(q0, j):
    return (3072 * (q0 + 4 + 2 * j) + 499) // (32767 - 3072)


def weak(q0, j):
    return (6144 * (q0 + 4 + j) + 499) // (32767 - 6144)


@cache
def upper(q0, h):
    result = 0
    for middle in range(1, 8):
        for edges in range(3):
            k = middle + edges
            if not k + 1 <= h <= k + middle:
                continue
            total = q0
            for j in range(1, middle):
                total += 50 if j < h - k else min(50, weak(total, j) + 4)
            omitted_middle = (7 - middle) * single(total, middle)
            total += 50 * edges
            omitted_edges = (2 - edges) * single(total, k)
            result = max(result, total + omitted_middle + omitted_edges + 2 * (10 - k))
    return result


@cache
def required(total, rank):
    if rank == 9:
        return 0
    return max(
        0, (32767 * (total - 4 - 50 * rank) - 500) // (6144 * (9 - rank)) + 1 - rank
    )


def ordinary():
    checked = 0
    for x in range(10):
        for y in range(x + 1):
            for u in range(max(0, x - 7), min(2, x) + 1):
                for v in range(max(0, y - 7), min(2, y) + 1):
                    h0 = x + y - min(u, v)
                    for total in range(1, 423):
                        needed = required(total, x) + required(total, y)
                        for high in range(4):
                            for h in range(2, 17):
                                loss = total - 8 * (6 - high) * max(h, h0)
                                if loss < needed or loss + x + y < 8 * h0 * (1 + high):
                                    continue
                                first = 50
                                if min(x - u, y - v) == 0:
                                    first = min(first, 4 + (6144 * loss + 499) // 32767)
                                checked += 1
                                assert total > upper(first, h), (
                                    x,
                                    y,
                                    u,
                                    v,
                                    total,
                                    high,
                                    h,
                                )
    print(checked, "potential obstructions excluded")


def sparse():
    for exterior in range(24, 97):
        for total in range(exterior, 97):
            loss = total - exterior
            if total >= 64:
                assert 32767 * (total - 52) - 6144 * 56 >= 500
                continue
            high = max(0, 6 - exterior // 8)
            if total >= 54:
                assert 32767 * (total - 50) - 6144 * (loss // 2 + 1) >= 500
                high = 6 - exterior // 16
            if high < 4:
                assert 32767 * (exterior // 2 - 4) - 6144 * loss >= 500
                for h0 in range(1, 17):
                    assert high + max(0, 4 - (loss + 2 * h0) // (8 * h0)) >= 4


for row in range(23, 29):
    geometry(row)
ordinary()
sparse()
for h in range(1, 17):
    d = 8 * h - 1
    assert max(4096 * d + 2049, 8192 * (d // 2) + 4096) + 1 <= 32767 * h - 2000
assert 6 * (1024 + 18 + 2 + 10) < 2**13
print("four joint bands per row")
