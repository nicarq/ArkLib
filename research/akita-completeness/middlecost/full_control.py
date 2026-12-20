from fractions import Fraction as F
from itertools import product
from math import ceil

Q = 2**32 - 99


def rank(a):
    b = [row[:] for row in a]
    n, m = len(b), len(b[0])
    height = 0
    for k in range(m):
        i = next((x for x in range(height, n) if b[x][k] % Q), None)
        if i is None:
            continue
        b[height], b[i] = b[i], b[height]
        f = pow(b[height][k], -1, Q)
        b[height] = [(x * f) % Q for x in b[height]]
        for x in range(n):
            if x != height:
                b[x] = [(y - b[x][k] * z) % Q for y, z in zip(b[x], b[height])]
        height += 1
    return height


def slope():
    active = list(range(1, 2560, 43))
    assert len(active) == 60 and active[-1] == 2538
    starts = [6 * c - 256 * r for r, c in enumerate(active)]
    assert starts == list(range(6, 126, 2))
    assert starts[-1] + 5 == 129
    assert all(c > 4 for c in active[1:])
    assert active[0] == 1
    signs = [1 if (pow(i, 3, 1031) + i) % 1031 <= 515 else -1 for i in range(1024)]
    raw = [[None] * 256 for i in range(49)]
    for i, y in enumerate(signs):
        value = y * 128
        for e in range(11):
            d = (value + 4) % 8 - 4
            value = (value - d) // 8
            if not d:
                continue
            assert e == 2 and d == 2 * y
            row, j = divmod((11 * i + e) // 8, 256)
            if j >= 130:
                assert row < 5 and raw[row][j] is None
                raw[row][j] = ((11 * i + e) % 8, d)
        assert value == 0
        row, j = divmod(16768 + 11 * i, 256)
        if row < 109 and j >= 130:
            assert row >= 65 and raw[row - 60][j] is None
            raw[row - 60][j] = (0, y)
    seen = set()
    sizes = []
    for g in range(11):
        cols = [j for j in range(130, 256) if j % 11 == g]
        block = []
        for row, values in enumerate(raw):
            group = {values[j][0] for j in cols if values[j] is not None}
            if not group:
                continue
            assert len(group) == 1
            seen.add(row)
            block.append([values[j][1] if values[j] else 0 for j in cols])
        assert rank(block) == len(block)
        sizes.append(len(block))
    assert len(seen) == 49
    assert F(251, 250) * (F(1, 2**128) + 88 * F(2 * (ceil(F(Q, 8)) + 2), Q) ** 256) < F(
        1, 2**100
    )
    print("modular row ranks by slope residue", *sizes)


def cells():
    for j in range(512):
        channels = {v for v in range(1024) if (j - 3 * v) % 512 in (0, 1)}
        assert len(channels) == 4
        keys = []
        for b, v in product(range(16, 29), channels):
            cell = 1024 * b + v
            t, u = divmod(cell - 15808, 128)
            assert 0 <= t < 109
            group, rem = divmod(u, 16)
            keys.append((t, group, rem % 2))
        assert len(set(keys)) == 52
    print("all native halves distinct for 52 logical channels in each of 512 columns")


if __name__ == "__main__":
    slope()
    cells()
