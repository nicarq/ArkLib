from collections import Counter
from itertools import combinations

from capacity import allowed, hit

assert __debug__


def source(G):
    raw = {16768 + 11 * g + i - 109 * 256 for g in G for i in range(11)}
    assert raw <= set(range(128))
    at = 128 * 2048
    names = [
        "C",
        "A",
        "B",
        "D",
        "bitsB",
        "bitsD",
        "upperB",
        "upperD",
        "bitsB2",
        "bitsD2",
        "upperB2",
        "upperD2",
    ]
    widths = [
        11 * 256,
        11 * 2048,
        11 * 2048,
        11 * 256,
        32 * 2048,
        32 * 256,
        11 * 128,
        11 * 128,
        32 * 128,
        32 * 128,
        11 * 64,
        11 * 64,
    ]
    binary = set()
    for name, width in zip(names, widths):
        if name != "C" and "D" not in name:
            target = binary if name.startswith("bits") else raw
            target.update(range(at // 2048, (at + width - 1) // 2048 + 1))
        at += width
    assert 109 * 256 * 2048 + at == 57546368
    assert len(raw) == 11 * len(G) + 26
    return raw, binary - raw


def census(G, drop_high=False):
    raw, binary = source(G)
    rows = [set() for _ in range(30)]
    for c in raw | binary:
        for d in range(2 if drop_high or c in binary else 3):
            b, k = divmod(3 * c + d, 64)
            rows[b].update(range(16 * k, 16 * k + 16))
    base = 12288 + 109 * 32
    assert base == 15 * 1024 + 416
    rows[15].update(range(416, 448))
    offset = 12288 + 110 * 32 + 109 * 128
    assert offset == 29 * 1024 + 64
    rows[29].update(range(64, 3908608 // 128 - 29 * 1024))
    B = {b for b, row in enumerate(rows) if row}
    P = Counter((30 + 10 * b + i) % 64 for b in B for i in range(10))
    M = Counter(p for row in rows for p in row)
    return (
        rows,
        [P[i] for i in range(64)],
        [M[p] for p in range(1024)],
        [P[j // 8] + (j // 8 in B) for j in range(512)],
    )


def replay():
    pool = allowed(0)
    assert pool == tuple(range(1013, 1024))
    assert 11 * (pool[0] - 896) == 1287
    for size in range(2, 12):
        ceiling = [0] * 8
        for G in combinations(pool, size):
            D = set(range(64)) - set.union(*(hit(11 * g) for g in G))
            rows, P, M, W = census(G)
            L = [16 * k + i for k in D for i in range(16)]
            bounds = [
                len(D),
                sum(k + 32 in D for k in D),
                sum(map(bool, rows)),
                max((M[p] for p in L), default=0),
                (15 + sum(M[p] for p in L)) // 16,
                sum(W[3 * p % 512] for p in L),
                max(W),
                max(P),
            ]
            ceiling = list(map(max, ceiling, bounds))
        print(size, *ceiling)
        assert ceiling[2] <= 12 and ceiling[3] <= 9 and ceiling[4] <= 216
    for drop in [False, True]:
        ceiling = [0] * 13
        for G in combinations(pool, 2):
            rows, P, M, W = census(G, drop)
            B = {b for b, row in enumerate(rows) if row}
            for h in range(10):
                bad = Counter(
                    (30 + 10 * b + i) % 64
                    for b in B
                    for i in set(range(4 if b == 29 else 1)) | {h}
                )
                unpaid = [bad[j] + (j in B) for j in range(64)]
                bounds = [
                    len(B),
                    max(P),
                    max(W),
                    max(M),
                    sum(M),
                    max(x + y for x, y in zip(M, M[512:])),
                    *(sum(x >= i for x in W) for i in range(2, 5)),
                    *(sum(x >= i for x in unpaid) for i in range(1, 5)),
                ]
                ceiling = list(map(max, ceiling, bounds))
        print(drop, *ceiling)
        assert ceiling[:3] == [10, 3, 4] and ceiling[3] <= 7 and ceiling[5] <= 10
        assert ceiling[-4:] == [29, 10, 2, 0]


if __name__ == "__main__":
    replay()
