from collections import Counter
from itertools import combinations

from rich import bound

from middle import cuts, entropy, geometry, options, value

assert __debug__


def setup_check():
    q = 2**32 - 99
    assert q**4 > (5 * 2048 * 64**2) ** 5
    for p in geometry(2):
        assert sum(8 * l // 11 for l, t in p) >= 14
        assert sum(l for l, t in p) == 21
    assert 21 * 6144 - 14 * 256 + 171 == 125611


def reserve(rows, k, v, cut, L):
    a, *b = cut
    b += [10] * (12 - len(b))
    assert k < entropy(L)
    assert a >= 10 and sorted(b) == b and 0 <= min(b) <= max(b) <= 10
    total = a * v
    single = []
    pairs = []
    for p, n in rows.items():

        def best(q, kk):
            return max(
                10 * d + sum(b[l] * w for l, w in values) - a * e
                for d, values, e in options(q, kk)
            )

        full = best(p, k)
        total += n * full

        def gain(indices, p=p, full=full):
            h = sum(entropy(p[j][0]) for j in indices)
            rest = tuple(x for i, x in enumerate(p) if i not in indices)
            return full - best(rest, 0) + a * (h - k) - 2048 * 320 * len(indices)

        available = [j for j, (l, t) in enumerate(p) if l >= L]
        if available:
            single.extend(n * [min(gain([j]) for j in available)])
            pairs.extend(gain(indices) for indices in combinations(available, 2))
    return (total - min([sum(sorted(single)[:2])] + pairs)) // 320


def staircase(rows, step, L, v, stop):
    small = Counter()
    for p, n in rows.items():
        small[tuple((l, t) for l, t in p if l < L)] += n
    last = 190464
    while last > stop:
        k = bound(last, 11 - step) + 163
        low = min(value(rows, k, v, c) for c in cuts)
        if low >= last:
            y = min(reserve(rows, k, v, c, L) for c in cuts)
            z = 5120 + min(value(small, k, v, c) for c in cuts)
            low = max(y, z)
        assert low < last, (last, k, low)
        last = low
    return last


if __name__ == "__main__":
    setup_check()
    print(staircase(geometry(2), 9, 10, 125611, 34400))
