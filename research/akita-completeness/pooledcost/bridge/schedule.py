from fractions import Fraction as F
from itertools import pairwise
from math import ceil
from pathlib import Path

from separation import image

PPB = 10**9
LIMIT = 44


def derivative(p, x):
    return p[1] + 2 * p[2] * x + 3 * p[3] * x**2 + 6 * p[6] * x**5


def tangent(p, x, y):
    return (
        p[0]
        + x * (p[1] + x * (p[2] + x * (p[3] + x**3 * p[6])))
        + derivative(p, x) * (y - x)
    )


def interval(p, slope, offset):
    if not slope:
        assert offset == 0
    n = 2**20
    a, b = -128 * n, 128 * n
    while b - a > 1:
        c = (a + b) // 2
        if derivative(p, F(c, n)) >= slope:
            b = c
        else:
            a = c
    x, y = F(a, n), F(b, n)
    assert derivative(p, x) <= slope <= derivative(p, y)
    return min(tangent(p, x, t) - slope * t - offset for t in (x, y))


def hinges():
    points = [F(j, 50) for j in range(53)] + [F(2)]
    val = list(map(image, points))
    assert val[0] == 0
    sl = [(v - u) / (b - a) for a, b, u, v in zip(points, points[1:], val, val[1:])]
    assert 0 == sl[0] and all(a <= b for a, b in pairwise(sl))
    assert sl[-1] == image(F(3)) - image(F(2)) < LIMIT
    return sorted({(s, y - s * x) for x, y, s in zip(points, val, sl)})


def polynomials():
    rows = Path(__file__).with_name("polynomials.txt").read_text().splitlines()
    for row in rows:
        u, a, *vec = map(int, row.split())
        assert 0 < u <= 1000 and 0 < a < 1000
        assert len(vec) == 7 and min(vec) >= 0 and vec[4] == vec[5] == 0
        assert (
            20 * vec[6] * (4 * vec[2]) ** 3 >= vec[3] * (9 * vec[3]) ** 3 and vec[6] > 0
        )
        yield F(u, 1000), F(a, 1000), tuple(F(v, 10**15) for v in vec)


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    lines = hinges()
    rows = list(polynomials())
    assert len({(u, a) for u, a, _ in rows}) == len(rows)
    print("schedules and supporting lines", len(rows), len(lines))
    bottom = min(interval(p, s / 20, t + s * a) for _, a, p in rows for s, t in lines)
    assert bottom >= 0
    print("minimum surplus in trillionths", bottom * 10**12 // 1)
    print("Lipschitz upper, scaled by 1000", ceil(1000 * lines[-1][0]))


if __name__ == "__main__":
    main()
