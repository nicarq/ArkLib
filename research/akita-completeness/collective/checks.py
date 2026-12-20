"""Cross-check the discrete support calculation and the saved image layout."""
from fractions import Fraction as F
from itertools import combinations, product
from math import ceil

from support import LEVELS, RATIO, TRIAL, T, at, frontier, grid, hull, source
from combined import ratio
from pack import read


def brute(points, x):
    lines = [F(points[-1][1])]
    for (a, b), (c, d) in combinations(points, 2):
        slope = F(d-b, c-a)
        if all(v <= b+slope*(u-a) for u, v in points):
            lines.append(b+slope*(x-a))
    return ceil(min(lines))


def check_support():
    total = 0
    for jumps in product(range(3), repeat=4):
        data = [(j*j, sum(jumps[:j])) for j in range(5)]
        upper = hull(data)
        for m in (1, 17, 2000):
            assert ratio(upper, m) == max(ceil(F(25000*y*m, 15000*m+37*x)) for x,y in data)
        for n in range(52):
            x = F(n, 3)
            assert at(upper, n, 3) == brute(data, x)
            total += 1
    print("toy support comparisons", total)
    count = 0
    for index, k, cap, width, v in [(886, 6, 4710, 1408, 12714),
                                    (920, 8, 7520, 1291, 31617),
                                    (670, 1, 0, 1940, 0)]:
        x = RATIO*(10**9*v+k*width**4)
        points = frontier(index, k, cap)
        value = at(points, x.numerator, x.denominator)
        a, b = max(point for point in points if point[0] <= x)
        c, d = min(point for point in points if point[0] > x)
        line = lambda y: b+F(d-b, c-a)*(y-a)
        assert ceil(line(x)) == value
        m = 10**9*v+k*width**4
        bill = ratio(points, m)
        assert bill == max(ceil(F(25000*p*m, 15000*m+37*g))
                           for g, p in zip(grid(k, cap), LEVELS[index:]))
        for gap, price in zip(grid(k, cap), LEVELS[index:]):
            assert price <= line(gap)
            count += 1
    print("physical grid prices covered by both line calculations", count)
    assert TRIAL+T**4096 < F(1, 250) and TRIAL+T**4096 > F(3998, 10**6)
    assert F(1, 250)+T**4096 > F(1, 250)


def check_inputs():
    data = read()
    for name, cells in data.items():
        cols = source.inputs(None, name)[0]
        sums = [0]*512
        for offset, x in enumerate(cells):
            sums[(240+offset) % 512] += x
        assert sums == [c["images"] for c in cols]
        assert all(c["v"] >= 18903 for c in cols)
    assert len(set(map(tuple, data.values()))) == 68
    print("image column sums checked", len(data)*512)
    assert not any(data["zero_s0"])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    check_support()
    check_inputs()
