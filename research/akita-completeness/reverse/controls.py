"""Independent layout scan, digit convolution and finite examples."""
from collections import Counter
from itertools import product
from bounds import digit_pairs, Q


def convolution(k):
    counts = [1]
    for _ in range(k):
        nxt = [0]*(len(counts)+15)
        for i, n in enumerate(counts):
            for j in range(16):
                nxt[i+j] += n
        counts = nxt
    assert sum(counts) == 16**k
    assert sum(v*v for v in counts) == digit_pairs(k)


def geometry():
    for b in range(23, 29):
        slots = [i-15808 for i in range(b*1024, (b+1)*1024)]
        touched = Counter(i//128 for i in slots)
        assert list(touched) == list(range(8*b-124, 8*b-115))
        assert list(touched.values()) == [64]+[128]*7+[64]
        assert max(touched) < 109
        used = {}
        for j in range(1024):
            span = [16768+11*j+i for i in range(11)]
            part = [i for i in span if i//256 in touched]
            if part:
                used[j] = part
        missing = sum(11-len(s) for s in used.values())
        assert len(used) <= 211 and missing <= 17
        boundary = Counter()
        for part in used.values():
            if len(part) < 11 or part[0]//256 != part[-1]//256:
                boundary.update(i % 256 for i in part)
        cost = sum(count for _, count in boundary.most_common(10))
        assert cost+missing <= 78
        saving = []
        for band in range(4):
            pivots = {256*r+64*band+j for r in touched for j in range(64)}
            fixed = sum(i < 16768 for i in pivots)
            images = sum(len(span) == 11 and set(span) <= pivots for span in used.values())
            saving.append(3*fixed+images)
        assert min(saving) >= 36
        if b == 23:
            assert set(range(64)) <= used.keys()
        if b == 28:
            assert used[802] == [25600]
        print("block", b, "observed", len(used), "missing", missing, "ten pivots", cost,
              "min savings", min(saving))
    for j in range(256, 320):
        x = 128**(j%5)
        assert x <= (Q-1)//2 and 0 <= j//5 < 512
        for plane in range(5):
            v = ((x+64) % 128)-64
            assert v == int(plane == j%5)
            x = (x-v)//128
        assert x == 0
    print("64 coordinate rows expose band 4 in block 23, without using low positions")


def character_sum():
    p = 7
    grid = list(product(range(p), repeat=2))
    digits = [(i//3, i%3) for i in range(p)]
    sums = [tuple(u+v for u, v in zip(x, y)) for x, y in product(digits, repeat=2)]
    coefficients = Counter()
    for x, y in product(sums, repeat=2):
        for a, b in grid:
            coefficients[(a*(x[0]-y[0]) + b*(x[1]-y[1])) % p] += 1
    pairs = sum(n*n for n in Counter(sums).values())
    assert len({coefficients[t] for t in range(1, p)}) == 1
    assert coefficients[0]-coefficients[1] == len(grid)*pairs
    assert pairs <= (1+4+9+4+1)**2
    lines = [(1, i) for i in range(p)]+[(0, 1)]
    is_flat = lambda a, b, x, y: (a*x+b*y) % p == 0
    assert all(sum(is_flat(a, b, x, y) for a, b in grid) == p for x, y in lines)
    assert all(any(is_flat(a, b, x, y) for x, y in lines) for a, b in grid)
    print("F7 fourth moment", pairs, "matched exactly, fixed bad 7/49 vs adaptive 49/49")


def chart_count():
    p = 3
    space = list(product(range(p), repeat=3))
    by_rank = Counter()
    distinct = set()
    for v in space[1:]:
        for w in space:
            line = frozenset(tuple((b+t*a) % p for b, a in zip(w, v)) for t in range(p))
            if line in distinct:
                continue
            distinct.add(line)
            by_rank[int(v[0:2] != (0, 0))] += 1
    assert by_rank == {0: p**2, 1: (p+1)*p*p**2}
    print("F3 affine lines with fixed/varying interior", by_rank[0], by_rank[1])


if __name__ == "__main__":
    for n in (16, 128):
        convolution(n)
    print("both digit-pair counts agree with repeated convolution")
    geometry()
    character_sum()
    chart_count()
