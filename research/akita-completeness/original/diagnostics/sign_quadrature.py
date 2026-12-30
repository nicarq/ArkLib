from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb, prod

assert __debug__


def _starts(n, degree):
    m = n - 1 - degree % 2
    order = degree // 2

    def polynomial(x):
        a, b = 0, 1
        for j in range(1, order + 1):
            numerator = (m - 2 * x) * b - (m - j + 2) * a
            assert numerator % j == 0
            a, b = b, numerator // j
        return b

    starts = []
    sign = 1
    for i in range(1, m + 1):
        if sign * polynomial(i) <= 0:
            starts.append(i)
            sign *= -1
    assert len(starts) == order
    return starts


@cache
def _mass(n, degree):
    starts = _starts(n, degree)
    grid = [comb(n, i) for i in range(n + 1)]
    for _ in range(12):
        nodes = [0] + [i for p in starts for i in (p, p + 1)] + [n] * (degree % 2)
        assert len(nodes) == degree + 1 and nodes == sorted(set(nodes)) and nodes[-1] <= n
        values = [prod(i - j for j in nodes) * w for i, w in enumerate(grid)]
        weights = []
        for i in nodes:
            denominator = prod(i - j for j in nodes if j != i)
            numerator = sum(v // (x - i) for x, v in enumerate(values) if v)
            weights.append((Fraction(numerator, denominator) + grid[i]) / 2**n)
        if min(weights) >= 0:
            for t in range(degree + 1):
                moment = sum(w * comb(i, t) for i, w in zip(nodes, weights, strict=True))
                assert moment * 2**t == comb(n, t)
            roots = nodes[1:]
            scale = prod(-j for j in roots)
            q = [prod(i - j for j in roots) for i in range(n + 1)]
            assert q[0] == scale and all(v * scale >= 0 for v in q)
            assert sum(v * b for v, b in zip(q, grid, strict=True)) == weights[0] * 2**n * scale
            return weights[0]
        for j, w in enumerate(weights):
            if w < 0:
                assert 0 < j <= 2 * len(starts)
                starts[(j - 1) // 2] += 1 if j % 2 else -1
    raise ArithmeticError((n, degree))


def _enumerate(n, degree):
    best = 1
    for roots in combinations(range(1, n + 1), degree):
        scale = prod(-r for r in roots)
        values = [Fraction(prod(i - r for r in roots), scale) for i in range(n + 1)]
        if min(values) >= 0:
            best = min(best, sum(comb(n, i) * v for i, v in enumerate(values)) / 2**n)
    return best


def _check():
    for n in range(3, 11):
        for degree in range(n + 1):
            assert _mass(n, degree) == _enumerate(n, degree)
    for n, degrees in ((930, (42, 48, 53)), (850, (42, 50, 54)), (418, (54, 63, 70))):
        for d, (charge, budget) in zip(
            degrees, ((1, 4061), (512 * 511, 4061), (512 * 511, 1)), strict=True
        ):
            target = Fraction(budget, charge * 2**150)
            assert _mass(n, d) < target <= _mass(n, d - 1)
            print(n, charge, budget, d)


if __name__ == "__main__":
    _check()
