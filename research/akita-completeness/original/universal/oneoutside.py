assert __debug__


def table(row, columns, seen):
    start = 256 * (4 + 8 * (row - 16)) - 16768
    entries = {}
    for i in range(9):
        for j, c in enumerate(columns):
            index = start + 256 * i + c
            if index >= 0 and index // 11 not in seen:
                entries.setdefault(index // 11, []).append((i, j))
    groups = []
    for v in entries.values():
        i = v[0][0]
        assert all(a == i for a, b in v)
        assert [b for a, b in v] == list(range(v[0][1], v[-1][1] + 1))
        groups.append((i, v[0][1], v[-1][1]))
    return groups, set(entries)


def shape(groups, n):
    assert len(groups) <= n
    bad = []
    for c in range(n):
        f = sum(b < c for i, a, b in groups)
        y = {i for i, a, b in groups if a <= c <= b}
        assert f <= c
        if f == c and len(y) >= 2:
            bad.append(y)
        assert sum(a == c for i, a, b in groups) <= 1 or c == 0
    return bad


def check(row, b, sign):
    full = [(64 * (b + 1) + c) % 256 for c in range(192)][::sign]
    cut = next((j for j in range(1, 192) if abs(full[j] - full[j - 1]) > 1), 192)
    first, second = full[:cut], full[cut:]
    base, g = table(row, first, set())
    offset = next(c for c in range(11) if not any(a == c + 1 for i, a, z in base))
    tail = first[offset:]
    groups, _ = table(row, tail, set())
    assert len(tail) >= 54
    assert shape(groups, len(tail)) == [{i for i, a, z in groups if a == 0}]
    assert all(sum(z == j for i, a, z in base) <= 1 for j in range(offset))
    two, _ = table(row, second, g)
    return shape(two, len(second))


for row in range(23, 29):
    for b in range(4):
        x, y = (check(row, b, sign) for sign in [1, -1])
        assert all(len(a & b) < 2 for a in x for b in y)
        print(row, b, x, y)
assert 48 * 2 * 192 * 10 * 9 < 2**21
