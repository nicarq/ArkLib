from collections import Counter
from itertools import product

from lowmask import check_layout, low_capacity
from rich import bound, cost

from middle import cuts, entropy, geometry, value, words

assert __debug__


def staircase(r, step, stop):
    rows = Counter(
        tuple(sorted((t, t) for l, t in p))
        for p, n in geometry(r).items()
        for j in range(n)
    )
    last = 190464
    while last > stop:
        k = bound(last, 11 - step) + 160
        low = min(value(rows, k, 135339, c) for c in cuts)
        assert low < last
        last = low
    return last


def sparse(r):
    assert sum(n * sum(l == 0 for l, t in p) for p, n in geometry(r).items()) == 4
    assert 6 * 511 < 1024 * (9 - 6)
    assert bound(1024 + 4352, 2) + 170 < 5887
    for p, q in product(geometry(r), repeat=2):
        assert sum(words(t) for l, t in p if l) <= 4352
        lengths = sorted(l for l, t in p + q if l)
        assert sum(lengths[:5]) >= 31
    assert 31 * 5888 - 1 > 2 * (bound(1024 + 2 * 4352, 2) + 171) + 129024 + 170


def many(a, step, k, m):
    if m == 1:
        assert step * (5888 - k) > k + 6315
        return
    assert 3 * min(entropy(m), 32768) > 4 * k + 6315
    for q in range(2, 5):
        h = q // 2 * entropy(m) + q % 2 * min(entropy(m), 32768)
        v = 4 * k + 6315 - h
        if v < 0 or 2 * v < (2 * step - q) * max(0, 5888 - k):
            continue
        assert 32 * step * a > 32768 * q + low_capacity(m, k) + v


def few(a, step, K, k, m):
    if m == 1:
        return
    s = min(44, 2 + 8 * (m - 1))
    loss = 2 * 12544 + 8 * sum(32 * (words(t) + 64) - entropy(t) for t in range(1, m))
    assert max(2 * step * 2944, 32 * step * a - loss) > (s + 1) * k + 6315
    hot = (135339 + 2 * k + 25088) // 32
    if m == 2:
        assert step - 6 >= 3
        assert 2 * 5888 > 2 * K + 372
        assert step * a > hot + 4 * 320 or 3 * 5888 > 4 * K + 454
    else:
        x = next(t for t in range(1, 12) if 2 * min(32768, entropy(t)) > 3 * K + 425)
        assert step * a > hot + 2048 + 8 * sum(words(l) + 64 for l in range(1, x))


if __name__ == "__main__":
    check_layout()
    assert 128 - 44 - 64 >= 16
    assert 150 + 10 == 160
    assert 152 + 33 * 4 + 170 == 454
    for r in (0, 3):
        sparse(r)
        print(r, staircase(r, 9, 31098))
    for a in range(1, 1 + (31098 + 4608) // 9):
        K = cost(a)
        k = K + 160
        m = next(t for t in range(1, 12) if entropy(t) >= 2 * K + 450)
        assert m <= 6
        many(a, 9, k, m)
        few(a, 9, K, k, m)
    print("two bands for rows 0 and 3")
