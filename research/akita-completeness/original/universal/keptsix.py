from collections import Counter
from fractions import Fraction

assert __debug__
q = 2**32 - 99
assert q**1024 > 2**32767


def slot(row, i, c):
    x = (4 + 8 * (row - 16) + i) * 256 + c - 16768
    return x // 11 if x >= 0 else None


def scan(row, start):
    table = [[slot(row, i, c) for c in range(256)] for i in range(9)]
    stop = start + 55
    seen = {}
    for i, cells in enumerate(table):
        for j, g in enumerate(cells[start:stop]):
            if g is not None:
                seen.setdefault(g, []).append((i, j))
    assert len(seen) <= 55
    ends = []
    for positions in seen.values():
        i, lo = positions[0]
        hi = positions[-1][1]
        assert positions == [(i, c) for c in range(lo, hi + 1)]
        ends.append(hi)
    assert all(sum(e < c for e in ends) <= c - 1 for c in range(1, 55))
    for c in range(start + 1, stop):
        assert sum(cells[c] != cells[c - 1] for cells in table) <= 1
    touched = set(seen)
    for c in [*range(stop, 256), *reversed(range(start))]:
        new = [
            cells[c]
            for cells in table
            if cells[c] not in touched and cells[c] is not None
        ]
        assert len(new) <= 1
        touched.update(new)
    counts = Counter(g for cells in table for g in cells if g is not None)
    assert set(counts) == touched and max(touched) < 1024
    assert [g for g, n in counts.items() if n == 1] == ([802] if row == 28 else [])
    print(
        "row", row, "start", start, "interior packets", len(seen), "total", len(touched)
    )
    assert all(
        n == 1 or max(cells.count(g) for cells in table) >= 2 for g, n in counts.items()
    )


def full_rank():
    for d, extra in [(4, 512), (5, 128)]:
        margin = 2**32
        for x in range(10):
            for y in range(10):
                for u in range(min(2, x) + 1):
                    for v in range(min(2, y) + 1):
                        h = x + y - min(u, v)
                        loss = d + x + y + max(0, x - 1) + max(0, y - 1)
                        both = 4096 + min(
                            4096 * loss + 4 * extra, 8192 * (loss // 2) + 8 * extra
                        )
                        pure = 2049 + 4096 * loss + 8 * extra
                        margin = min(margin, 32767 * max(1, h) - max(both, pure))
        assert q**768 > 2 ** (1022 + max(2049 + 8 * extra, 4096 + 4 * extra))
        assert margin >= 1022
        print("big ranks", d, "extra scalars", extra, "minimum slack", margin)


def cost():
    def dyadic(n):
        return Fraction(1, 2**n)

    lists = 1 + 65 + 65 * 64 // 2
    expressions = 6 * 2 * 55 * 512 * 9
    slots = 6 * 9 * 256
    singleton = 6 * 2 * 255
    assert expressions < 2**22
    prior = dyadic(320) + slots * dyadic(4094)
    tests = expressions * dyadic(187) + singleton * dyadic(4094)
    rank = 6 * 6 * dyadic(1021)
    axes = 6 * 18 * dyadic(500)
    assert prior + lists * (tests + rank + axes) < dyadic(154)
    print(expressions, "expressions per list,", lists, "lists, common loss < 2^-154")


for r, offset in enumerate((5, 11, 9, 7, 5, 6), 23):
    scan(r, offset)
full_rank()
cost()
