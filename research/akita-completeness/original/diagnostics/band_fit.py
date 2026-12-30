from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product

from mask_bands import _energy

assert __debug__
_J = range(4)
_LIMIT = 650


def _charge(samples, slope):
    total = F()
    for b in {b for _, b in samples}:
        lows = [l for l, z in samples if z == b]
        t = 17 - b
        if t <= 12:
            weight = sum((l >= t) + slope * l for l in lows)
            total += min(len(lows), weight / (1 + slope * t))
    return total


def _eligible(i, row):
    if i in row or not row:
        return False
    return all(
        sum(((min(x, 16 - x) if j in row else x) + j) ** 2 for j in _J) <= _LIMIT
        for x in range(17)
    )


def _minimum():
    subsets = [tuple(j for j in _J if mask >> j & 1) for mask in range(16)]
    rows = [
        [tuple(4 * i + j for j in row) for row in subsets if _eligible(i, row)]
        for i in _J
    ]
    graphs = [sum(g, ()) for g in product(*rows)]
    assert len(graphs) == 72

    @cache
    def price(v):
        opt = sum(min(sum(v[e] for e in row) for row in choices) for choices in rows)
        assert opt == min(sum(v[e] for e in g) for g in graphs)
        return opt

    return price


def _test():
    price = _minimum()
    stats = Counter()
    for a, b, c, d in product(range(5), repeat=4):
        rank = 2 if (a * d - b * c) % 5 else int(any((a, b, c, d)))
        vectors = [[], []]
        samples = []
        for x, y in product(range(5), repeat=2):
            u, v = a * x + b * y + 1, c * x + d * y + 2
            samples.append((_energy(x, y), _energy(u, v)))
            r = [2 * _energy(k, l) for k, l in [(x, y), (u, v), (x, u), (y, v)]]
            hits = tuple(int(i != j and r[i] + r[j] >= 17) for i in _J for j in _J)
            vectors[0].append(hits)
            if sum((z + i) ** 2 for i, z in enumerate(r)) > _LIMIT:
                assert price(hits) > 0
                vectors[1].append(hits)
        exact = sum(l + b >= 17 for l, b in samples)
        for bits in (10, 64, 200):
            slope = F(1, 2**bits)
            assert exact < _charge(samples, slope) <= exact + 25 * 12 * slope
        for z, vec in enumerate(vectors):
            total = tuple(map(sum, zip(*vec, strict=True))) if vec else (0,) * 16
            pre = price(total)
            post = sum(map(price, vec))
            assert post <= pre <= sum(total)
            for k, n in enumerate((len(vec), sum(total), pre, post, int(post < pre))):
                stats[rank, z, k] += n
    expected = [
        [(25, 280, 181, 181, 0), (25, 280, 181, 181, 0)],
        [(3600, 31980, 20720, 19944, 120), (2620, 28520, 18608, 18404, 104)],
        [(12000, 101040, 65672, 62400, 480), (8080, 87200, 57072, 56240, 424)],
    ]
    for r, pair in enumerate(expected):
        for z, counts in enumerate(pair):
            assert tuple(stats[r, z, k] for k in range(5)) == counts
            print("rank", r, "miss only", bool(z), counts)


if __name__ == "__main__":
    assert 512**2 * 57344 < 2**34
    assert (58302, 1167) == (50 * 1168 - 98, (29150 + 49) // 50 + (29152 + 49) // 50)
    _test()
