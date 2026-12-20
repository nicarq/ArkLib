from functools import cache
from itertools import combinations

from zero import minimum_rank, survivors, target, window


@cache
def windows(block):
    return tuple(window(block).values())


def configurations(n, e, blocks=range(23, 29)):
    for ends in combinations((0, 8), e):
        for middle in combinations(range(1, 8), n-e):
            rows = middle + ends
            for block in blocks:
                required = tuple(8*block-124+i > 65 for i in rows)
                fragments = [p for p in windows(block) if p.keys() <= set(rows)]
                for band in range(4):
                    yield rows, required, target(rows, band), fragments


def eligible(fragments, band, outside, interior):
    return [p for p in fragments if all(len(v-band) <= outside and
            (i in (0, 8) or len(v) <= interior) for i, v in p.items())]


@cache
def profiles(n, e, outside, interior):
    out = set()
    for rows, required, band, fragments in configurations(n, e):
        labels = eligible(fragments, band, outside, interior)
        sizes = [sum(len(p.get(i, ())) for p in labels) for i in rows]
        if any(need and not size for need, size in zip(required, sizes)):
            continue
        missing = 11*len(labels)-sum(sizes)
        inner = tuple(sorted(sizes[:-e], reverse=True))
        ends = tuple(sorted(sizes[-e:], reverse=True))
        out.add((missing, len(labels), inner, ends))
    return out


def row_cost(sizes, basis, free, dependent):
    return sum(min(size, free) if j < basis else min(size, free, dependent)
               for j, size in enumerate(sizes))


def scan(n, e):
    h = 2*n-e
    m = 10 if e == 1 else 17
    remaining = set()
    for d, r, f, u, g, v in survivors(n, e, m):
        w = 8*d-f-g-u-v
        for a in range(max(0, w-4*h+g+v), min(w, 4*h-f-u)+1):
            b = w-a
            low = minimum_rank(n, e, m, r, a, f, u)
            high = r-minimum_rank(n, e, m, r, b, g, v)
            for x in range(low, high+1):
                y = r-x
                outside = min(x-a, y-b)
                free = 4*h+outside
                inside = min(x if not f else free, y if not g else free)
                end = min(x+f if not u else free, y+g if not v else free)
                for miss, count, middle, ends in profiles(n, e, min(11, outside), min(11, inside)):
                    if count < max(x, y):
                        continue
                    def cost(p, i, j):
                        return (miss + row_cost(middle, i, inside, p+i)
                                + row_cost(ends, j, end, p+i+j))
                    if 16*r <= 3*min(cost(x, f, u), cost(y, g, v)):
                        remaining.add((d, r, f, u, g, v, outside, miss, count, middle, ends))
    return remaining


def one_endpoint(cases):
    assert {(d, r, f, u, g, v) for d, r, f, u, g, v, *_ in cases} == {
        (1, 8, 0, 1, 0, 1), (2, 14, 1, 0, 1, 0), (3, 20, 1, 1, 1, 1)}
    for d, r, f, u, g, v, outside, miss, count, middle, ends in cases:
        if r == 8:
            assert count == 4 and outside == 1 and miss == 6 and not sum(middle)
            assert 11*count-miss > 36+outside
            continue
        assert outside == 0 and miss > 6 and min(middle) <= 22
        assert max(middle) <= 33 and max(ends) <= 36
        if r == 14:
            assert 2*32+4*3*8+3*miss < 16*r
        else:
            assert (max(ends)+miss)//11 <= 4
            assert 2*32+3*3*11+4*32 < 16*r
    print("five live rows, one endpoint, excluded ranks 8, 14, 20 of the first observation")


def capacity(rows, labels, band, r, exact):
    if 2*len(labels) < r:
        return 0
    pieces = [[p[i] for p in labels if i in p] for i in rows]
    if not all(pieces):
        return 0
    positions = [set.union(*row) for row in pieces]
    missing = 11*len(labels)-sum(map(len, positions))
    if missing < 17:
        return 0
    outside = (r-12)//2
    total = missing
    for i, support in enumerate(positions):
        lost = max((max if exact else min)(len(part-support) for part in row)
                   for row in pieces[:3])
        dimension = r//2 if i < 3 else 32+outside
        total += min(dimension-lost, len(support), outside+len(support & band))
    return total


def two_endpoints(cases):
    assert {(d, r, f, u, g, v, miss) for d, r, f, u, g, v, _, miss, *_ in cases} == {
        (2, r, 0, 2, 0, 2, 17) for r in (22, 23, 24)}
    low_missing = survivors(5, 2, 10)
    for r in (22, 23, 24):
        assert (2, r, 0, 2, 0, 2) not in low_missing
        coarse = examined = 0
        for rows, _, band, fragments in configurations(5, 2, (27, 28)):
            labels = eligible(fragments, band, (r-12)//2, 11)
            if 3*capacity(rows, labels, band, r, False) < 16*r:
                continue
            coarse += 1
            for count in range((r+1)//2, len(labels)+1):
                for active in combinations(labels, count):
                    examined += 1
                    assert 3*capacity(rows, active, band, r, True) < 16*r
        print("two endpoints, rank", r, "coarse layouts", coarse, "active sets checked", examined)


def check():
    assert not scan(4, 1) and not scan(4, 2)
    print("four live rows, no surviving layout")
    one_endpoint(scan(5, 1))
    two_endpoints(scan(5, 2))
    masks = 6*4*512*2
    codes = masks*(512**2+512)
    projections = masks*2*9*212
    assert (codes << 2048)+projections < 1 << (4095-2013)
    print("combined raw cost including zero.py below 2^-2013")


if __name__ == "__main__":
    check()
