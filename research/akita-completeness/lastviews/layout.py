from fractions import Fraction as F
from itertools import product
from math import comb

from bounds import Q


def fixture(j):
    bad_rows = {j // 2} | {x + j // 8 for x in [0, 27, 55]}
    assert 32 <= j < 216 and not 128 <= j < 195
    assert j % 64 >= 53 and 109 not in bad_rows
    rows = set(range(1024))
    cols = set(range(2560)) - {j}
    for i in range(1024):
        if i % 128 == j // 11:
            rows.discard(i)
        for d in range(11):
            addr = (11 * i + d) // 8
            if addr == j or addr % 256 == j or 60 + addr // 256 in bad_rows:
                rows.discard(i)
            r, c = divmod(16768 + 11 * i + d, 256)
            if r in bad_rows or c == j:
                rows.discard(i)
    for z in range(256 * 60):
        if z // 256 in bad_rows or z % 256 == j:
            cols.discard(z // 6)
    anchor = 82 + j // 8
    labels = [
        i for i in rows if (16768 + 11 * i) // 256 == (16778 + 11 * i) // 256 == anchor
    ]
    complete = {h for h in range(512) if all(5 * h + d in cols for d in range(5))}
    return rows, cols, labels, complete


def static():
    rows, cols, labels, complete = fixture(118)
    assert (len(rows), len(cols), len(labels), len(complete)) == (945, 2373, 22, 426)
    assert set(labels) == set(range(710, 733)) - {720}
    assert 0 in complete
    cells = len(rows) * len(complete) * 2048
    singletons = [j for j in sorted(cols) if j < 1408]
    assert len(singletons) >= len(rows)
    print(
        "row, column, anchor and full polynomial choices",
        len(rows),
        len(cols),
        len(labels),
        len(complete),
    )
    print("free canonical words, low-only unit columns", cells, len(singletons))
    grid = F(2**32, Q) ** 256
    loss = F(251, 250) * (
        F(1, 2**289) + grid * (F(1, 16**43) + F(2**255, 16 ** (19 * 7)))
    )
    assert loss < F(1, 2**171)
    print("one address selected exception below 2^-171")


def layout():
    t = set()
    for r in range(110):
        for u in range(64):
            addr = 15808 * 128 + 256 * (64 * r + u)
            if addr >= 29 * 1024 * 128:
                t.add((r, u, (64 * (r - 82) + u) // 8, (addr // 2048) % 64))
    assert len(t) == 96
    assert {j for _, _, j, _ in t} == set(range(212, 224))
    assert all(j - 212 == a for _, _, j, a in t)
    r = {
        divmod((b * 1024 + 3 * 256 + i) // 128, 16)
        for b in range(32)
        for i in range(256)
    }
    assert r == set(product(range(16), (6, 7, 14, 15)))
    assert all(64 * a + j not in range(212, 224) for j in range(12) for a in range(10))
    for j in range(2, 12):
        for i in range(256):
            kept = [d for d in range(8) if (j, 2 * d + i // 128) not in r]
            assert kept == [0, 1, 2, 4, 5, 6]
    offset = 192 * 128 + (512 + 2048 + 5 * 256) * 8
    for d, n in [(128, 1024), (64, 128)]:
        assert offset // 2048 == (27 if d == 128 else 48)
        for width in (n, 2 * d):
            for i in range(width):
                assert len({(offset + b * width + i) // 128 for b in range(32)}) == 32
            offset += 32 * width
        offset += 2 * d * 8
    assert offset == 840 * 128
    print("T1 cells, moving binary taps, final cell", 2 * len(t), len(r), offset // 128)
    assert sum(comb(128, j) * (Q - 1) ** j for j in range(1, 13)) < 2**450


if __name__ == "__main__":
    layout()
    static()
