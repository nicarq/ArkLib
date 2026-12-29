from oneoutside import table


def shape(row, columns):
    groups, _ = table(row, columns, set())
    rows = {i for i, a, b in groups}
    for u in rows:
        assert sum(b - a + 1 for i, a, b in groups if i == u) == len(columns)
        assert sum(1 for i, a, b in groups if i == u) <= 6
    return len(groups), len(rows)


for row in range(23, 29):
    for b in range(4):
        full = [(64 * (b + 1) + c) % 256 for c in range(192)]
        cut = next((j for j in range(1, 192) if abs(full[j] - full[j - 1]) > 1), 192)
        first, second = full[:cut], full[cut:]
        groups, g = table(row, first, set())
        assert all(sum(a == j for i, a, z in groups) <= 1 for j in range(1, len(first)))
        assert all(
            sum(z == j for i, a, z in groups) <= 1 for j in range(len(first) - 1)
        )
        others, _ = table(row, second, g)
        assert all(
            sum(a == j for i, a, z in others) <= 1 for j in range(1, len(second))
        )
        assert sum(a == 0 for _, a, z in others) <= 2
        for r in range(2, 9):
            for z in range(1, r + 1):
                for start in range(11):
                    for k in range(1, 55):
                        m, n = shape(row, first[start : start + k])
                        q = z + k - 1
                        if m < q:
                            break
                        if n + q - m < min(k, r + 1):
                            break
                        if m == q:
                            break
                    if m <= q and n + q - m >= min(k, r + 1):
                        break
                if m <= q and n + q - m >= min(k, r + 1):
                    break
            assert m <= q and n + q - m >= min(k, r + 1)
            assert z <= r - (r >= 4)
            print(row, b, r, z)
assert 24 * 11 * 54 * (2 * 2 * 9 * 6) < 2**23
