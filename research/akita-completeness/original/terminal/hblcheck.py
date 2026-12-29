from collections import defaultdict
from itertools import combinations, product

assert __debug__
q = 2**32 - 99


def eliminate(matrix):
    a = [list(row) for row in matrix]
    m = len(a)
    n = len(a[0])
    rank = 0
    det = 1
    for col in range(n):
        pivot = next((i for i in range(rank, m) if a[i][col] % q), None)
        if pivot is None:
            continue
        if pivot != rank:
            a[rank], a[pivot] = a[pivot], a[rank]
            det = -det
        k = a[rank][col] % q
        det = det * k % q
        inv = pow(k, -1, q)
        for row in range(rank + 1, m):
            c = a[row][col] * inv % q
            if c:
                a[row] = [(x - c * y) % q for x, y in zip(a[row], a[rank], strict=True)]
        rank += 1
    return rank, det % q if m == n == rank else 0


def lift(tiles, slopes):
    return [
        list(row) + [s * x for x in row]
        for tile, s in zip(tiles, slopes, strict=True)
        for row in tile
    ]


def examples():
    x, y, z = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    triangle = ((x, y), (y, z), (z, x))
    for pair in combinations(triangle, 2):
        assert eliminate([a for tile in pair for a in tile])[0] == 3
    rank, det = eliminate(lift(triangle, [0, 1, 2]))
    assert rank == 6 and det in (2, q - 2)
    print("triangle determinant", det if det < q // 2 else det - q)
    coupled = [
        [[1] + [sign * int(i == j) for j in range(3)] for sign in (1, -1)]
        for i in range(3)
    ]
    for slopes in product(range(4), repeat=3):
        assert eliminate(lift(coupled, slopes))[0] <= 5
    assert eliminate(lift([[a] for tile in coupled for a in tile], [0, 1] * 3))[0] == 6
    assert all(
        [a + b for a, b in zip(*tile, strict=True)] == [2, 0, 0, 0] for tile in coupled
    )
    assert q**3 > q**2


def split():
    primary = set(range(234, 298))
    exterior = set(range(300)) - primary
    assert len(exterior) == 236

    def tile(i):
        return (i + 30) % 64

    assert {tile(i) for i in primary} == set(range(64))
    repeats = {1: 0, 8: 7, 14: 12}
    groups = defaultdict(list)
    for i in exterior:
        r, b = divmod(i, 10)
        groups[repeats.get(r, r), b].append(tile(i))
    assert len(groups) == 206
    edges = set()
    for group in groups.values():
        assert len(set(group)) == len(group) <= 2
        if len(group) == 2:
            edges.add(frozenset(group))
            assert eliminate([[1, t] for t in group])[0] == 2
    cycle = [tile(i) for i in (0, 10, 20)]
    assert len(set(cycle)) == 3
    assert all(frozenset(pair) in edges for pair in combinations(cycle, 2))
    print("236 products on 64 tiles, 206 underlying products, triangle", cycle)


if __name__ == "__main__":
    examples()
    split()
