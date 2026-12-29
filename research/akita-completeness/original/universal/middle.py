from collections import Counter
from functools import cache
from itertools import product

from resample import layout
from rich import bound, table

assert __debug__


def geometry(r):
    f = range((64 * r + 2) // 3, (64 * r + 64) // 3)
    c = range(64 * r // 3, (64 * r + 63) // 3 + 1)
    rows = range(66, 110) if c.start < 128 else range(65, 109)
    seen = []
    for i in rows:
        s = 256 * i - 16768
        m = []
        for g in sorted({(s + j) // 11 for j in c}):
            visible = [(s + j) % 11 for j in f if (s + j) // 11 == g]
            width = sum((s + j) // 11 == g for j in c)
            assert not visible or visible[0] == 0 or visible[-1] == 10
            m.append((len(visible), width))
        seen.append(tuple(sorted(m)))
    return Counter(seen)


def words(t):
    return 256 * ((t * 8 + 10) // 11)


def entropy(l):
    return 256 * (24 * l - (l * 8 + 10) // 11)


@cache
def options(row, k):
    output = []
    for w in product(range(3), repeat=len(row)):
        h = [(0, min(entropy(l), 32768), entropy(l))[a] for (l, t), a in zip(row, w)]
        free = max(0, k - sum(h))
        excess = max(0, sum(h) - k)
        values = []
        for (l, t), v, a in zip(row, h, w):
            extra = min(free, entropy(l) - v)
            free -= extra
            d = words(t) * 32 - entropy(l) + v + extra
            values.append((l, 32768 * a - d))
        output.append((32768 * sum(w) - sum(z for l, z in values), values, excess))
    return output


cuts = [
    (18, 0, 0, 0, 0, 0, 0, 0, 2, 5),
    (22, 0, 1, 1, 1, 1, 1, 2, 4),
    (25, 0, 0, 0, 0, 0, 0, 2, 5),
    (35, 0, 0, 0, 0, 0, 0, 4, 9),
    (46, 0, 0, 0, 0, 0, 2, 8),
    (35, 0, 0, 0, 0, 0, 4, 8),
    (25, 0, 0, 0, 0, 1, 4, 8),
    (33, 0, 0, 0, 0, 2, 6),
    (43, 0, 0, 0, 1, 5),
]


def value(row, k, v, cut):
    a, *b = cut
    b += [10] * (12 - len(b))
    assert a >= 10 and 0 <= min(b) <= max(b) <= 10 and sorted(b) == b
    return (
        a * v
        + sum(
            n
            * max(
                10 * d + sum(b[l] * z for l, z in values) - a * e
                for d, values, e in options(m, k)
            )
            for m, n in row.items()
        )
    ) // 320


def staircase(r, high, hot):
    rows = geometry(r)
    last = high
    while last >= (table(2, 1) + 1 if hot else 38000):
        k = bound(last, 1) + 171
        v = 5 * k + 171 - 65536 if hot else layout(r)[2] + 171
        if hot:
            assert 65535 >= 2 * k + 450
        low = (2048 if hot else 0) + min(value(rows, k, v, c) for c in cuts)
        assert low < last
        last = low
    return last


if __name__ == "__main__":
    for row in [0, 1, 2, 3, 4, 5, 10, 11]:
        assert table(2, 1) == 24491
        left = staircase(row, 86382, False)
        right = staircase(row, left, True)
        assert left <= 36909 and right <= 24491
        print(row, left, right)
