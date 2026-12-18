from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import ceil
from pathlib import Path
import runpy

from positions import sample, repair, ROOT


def matching():
    for count, limit in ((180, 12), (256, 27)):
        physical = {x: i for i in sample(count) for x in range(16768+11*i, 16779+11*i)}
        for a in range(4):
            masks = [0]*45
            for pos in physical:
                r, j = divmod(pos, 256)
                if j >= 16 and not 128 <= j < 195 and not 14 <= j-64*a < 53:
                    masks[r-65] |= 1 << j
            assert all(x.bit_count() > limit-(6 if a == 3 and k == 0 else 0)
                       for k, x in enumerate(masks))
            for size in range(2, 46):
                degrees = [0]*45
                for i in range(45):
                    for j in range(i):
                        if (masks[i] | masks[j]).bit_count() < size+limit:
                            degrees[i] += 1
                            degrees[j] += 1
                assert sum(v+1 >= size for v in degrees) < size
            assert {j for j in range(16, 256) if j in repair(a)}.isdisjoint(
                set(range(64*a+14, 64*a+53)))
    print("pair degree checks", 2*4*44)


def small_ring():
    def times(a, b):
        return tuple(sum(a[j]*b[(i-j)%4]*(1 if j <= i else -1) for j in range(4))%8
                     for i in range(4))
    units = ((1, 0, 0, 0), (0, 0, 0, 7), (3, 5, 2, 7), (2, 6, 7, 4))
    for a in (*units, (1, 1, 0, 0), (2, 0, 0, 0)):
        images = {times(a, b) for b in product(range(8), repeat=4)}
        assert (len(images) == 4096) == (a in units)
    print("radix-eight short input tests with degree four", 6*4096)


def hankel():
    p, width = 3, 4
    counts = Counter()
    for c in product(range(p), repeat=2*width-1):
        rows = [list(c[j:j+width]) for j in range(width)]
        rank = 0
        for j in range(width):
            pivot = next((i for i in range(rank, width) if rows[i][j]), None)
            if pivot is None:
                continue
            rows[pivot], rows[rank] = rows[rank], rows[pivot]
            for i in range(rank+1, width):
                a, b = rows[i][j], rows[rank][j]
                rows[i] = [(b*x-a*y)%p for x, y in zip(rows[i], rows[rank], strict=True)]
            rank += 1
        counts[rank] += 1
    assert counts[0] == 1 and counts[width] > 0
    assert all(sum(counts[j] for j in range(r+1)) <= p**(4*r+2) for r in range(1, width))
    print("toy Hankel ranks 0 through 4", *(counts[i] for i in range(5)))


def factors():
    types = Counter()
    for left, right in product(range(8), repeat=2):
        if not left and not right:
            continue
        if left & right:
            types["shared"] += 1
        elif left and right:
            types["separate"] += 1
        else:
            types["one"] += 1
    assert types == {"shared": 37, "separate": 12, "one": 14}
    print("B1 support masks, common active, disjoint, one factor", *map(types.get, ("shared", "separate", "one")))


def rounded():
    bound = runpy.run_path(str(ROOT / "shiftprice/controls.py"))["bound"]
    old = bound(False, 11)
    assert old == 6804
    ppm = ceil((old-131)*F(1053, 1051)+147)
    assert ppm < 7000
    print("cross-check using coarser moment ceilings, ppm", ppm)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    matching()
    small_ring()
    hankel()
    factors()
    rounded()
