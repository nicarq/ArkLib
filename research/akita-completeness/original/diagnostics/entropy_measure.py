from fractions import Fraction as F
from functools import cache
from itertools import product
from math import prod

import event_test

assert __debug__
_TARGET = F(1, 40)
_PRECISION = 1 << 64


def _series(x):
    assert 1 <= x <= 2
    z = (x - 1) / (x + 1)
    lo = 2 * sum(z**j / j for j in range(1, 33, 2))
    return lo, lo + 2 * z**33 / (33 * (1 - z * z))


@cache
def _bits(x):
    assert x > 0
    k = x.numerator.bit_length() - x.denominator.bit_length()
    if x < F(2) ** k:
        k -= 1
    low, high = _series(x / F(2) ** k)
    a, b = _series(F(2))
    return k + F(low * _PRECISION // b, _PRECISION), k + F(
        -(-high * _PRECISION // a), _PRECISION
    )


def _binary(x, y):
    terms = [(p, _bits(p / q)) for p, q in [(x, y), (1 - x, 1 - y)] if p]
    return tuple(sum(p * b[i] for p, b in terms) for i in [0, 1])


def _net(g, s, q):
    value = q * s / g
    assert _TARGET < value <= 1
    l, h = _binary(value, _TARGET)
    a, b = _binary(q, g)
    return l - b, h - a


def _millionths(interval):
    a, b = (x * 10**6 // 1 for x in interval)
    assert a == b
    return a


def _tilts():
    for n, count, s in [
        (18, 34361, F(37, 1000)),
        (18, 34361, F(3, 100)),
        (18, 24079, F(51, 2000)),
        (20, 96462, F(101, 4000)),
        (18, 34361, F(1, 20)),
    ]:
        g = F(count, 2**n)
        net = [_millionths(_net(g, s, q)) for q in (g, 5 * g / 4, 3 * g / 2, F(1))]
        assert net[0] > 0 and net[-1] < 0
        assert (net[1] > net[0]) == (s >= F(37, 1000))
        print("credit", s, "net millionths", *net)
    assert _millionths(_bits(F(100 * 2**136, 245))) == 134707218
    c = F(23239, 1000000)
    assert c + F(65536, 2**148) < _TARGET


def _finite_controls():
    tables = list(product(range(3), repeat=5))
    checked = 0
    for scores in product(range(3), repeat=3):
        v = [F(s, 2) for s in scores]
        u = sum(v) / 3
        for b in [1, 3, 8]:
            norm = (1 + b * u) ** 5
            tilted = [prod(1 + b * v[i] for i in t) for t in tables]
            assert sum(tilted) == len(tables) * norm
            for t, value in zip(tables, tilted, strict=True):
                assert (1 + b) ** sum(scores[i] for i in t) <= value * value
            checked += len(tables)
    print("mask products", checked)


def _weighted_loss():
    checked = 0
    for v in product((F(0), F(1, 4), F(1, 2), F(1)), repeat=3):
        x = sum(v) / 3
        for u, b, n in product((F(1, 4), F(1, 2), F(3, 4)), (1, 3, 7, 32), range(1, 6)):
            if u < x:
                continue
            assert u * ((1 + b * x) ** n - 1) <= x * ((1 + b * u) ** n - 1)
            for m in range(1, n + 1):
                cap = F((1 + b) ** m, 2) / (1 + b * u) ** n
                if cap < 1:
                    continue
                p = F(sum(sum(t) >= m for t in product(v, repeat=n)), 3**n)
                assert 2 * u * cap * p <= x
                checked += 1
    assert checked == 1851
    print("centered products", checked)
    for k in (2, 4, 16, 64, 1024):
        n = 40 * (k - 1)
        count = 2 * k - 1
        b = 78 * k - 79
        assert 2 * F(n, count) * (1 + b * _TARGET) == 1 + b
        assert F(k - 1, n) == _TARGET
        assert all(
            sum((t - d) % count >= k - 1 for d in range(count)) == k
            for t in range(count)
        )
        print("boundary ratio", k, F(count, k))


def _prices():
    def deficit(x):
        return max(0, 1 - 40 * x)

    grid = [F(k, 320) for k in range(321)]
    for x, u in product(grid, repeat=2):
        surcharge = 1 - x / (2 * u) if x <= u and u else 0
        assert deficit(x) <= deficit(u) + (1 - deficit(u)) * surcharge
    for x, e in product(grid, grid[1:]):
        u = max(0, min(x, _TARGET) - e)
        assert u == 0 or 0 < u < x
        assert deficit(u) <= deficit(x) + 40 * e
    assert F(100, 4096 * 245) < F(1, 10000)
    print(
        "price comparisons",
        len(grid) ** 2,
        "credit comparisons",
        len(grid) * (len(grid) - 1),
    )


def _history_costs():
    passed = 0
    gaps = 0
    for h in event_test._affine_supports():
        prices = [F(i.bit_count(), 4) for i in h if i]
        z = sum(prices, F(0)) / len(h)
        if z == 0:
            assert h == {0}
            continue
        for weights in [prices, [F(1)] * len(prices)]:
            law = [w / sum(weights) for w in weights]
            cost = [
                sum(
                    a * _bits(len(h) * a / p)[i]
                    for a, p in zip(law, prices, strict=True)
                )
                for i in [0, 1]
            ]
            exact = _bits(1 / z)
            if weights == prices or len(set(prices)) == 1:
                assert cost[0] <= exact[1] and exact[0] <= cost[1]
            else:
                assert cost[0] > exact[1]
                gaps += 1
            passed += 1
    print("history costs", passed, "strict uniform gaps", gaps)
    assert passed == 612 and gaps > 0


def _quantiles():
    supports = event_test._affine_supports()
    assert len(supports) == 307
    checked = 0
    different = 0
    for h in supports:
        v = {i: F(i.bit_count(), 4) for i in h}
        for k in [1, 2, 3]:
            delta = F(1, 2**k)
            above = min(
                y
                for y in set(v.values())
                if sum(x <= y for x in v.values()) > delta * len(h)
            )
            affordable = min(
                max(v[i] for i in subset)
                for subset in event_test._subsets(h)
                if len(subset) > delta * len(h)
            )
            assert affordable == above
            if sum(x < above for x in v.values()) == delta * len(h):
                different += 1
            checked += 1
    assert different > 0
    print("affine quantiles", checked, "boundary atoms", different)


if __name__ == "__main__":
    _tilts()
    _finite_controls()
    _weighted_loss()
    _prices()
    _history_costs()
    _quantiles()
