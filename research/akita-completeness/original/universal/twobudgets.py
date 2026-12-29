from collections import Counter
from functools import cache
from itertools import product

from rich import bound

from middle import cuts, entropy, geometry, words

p0 = Counter(
    {
        tuple(sorted(((u, u, 0), (11 - u, 11 - u, 1), (11, 11, 0)))): 4
        for u in range(1, 11)
    }
)
p0[((11, 11, 0), (11, 11, 0))] = 4
assert __debug__


def layout():
    expected = Counter()
    for p, n in p0.items():
        expected[tuple(sorted(t for l, t, u in p))] += n
        assert sum((8 * l) // 11 for l, t, u in p) >= 15
    for r in (0, 3):
        actual = Counter()
        for p, n in geometry(r).items():
            actual[tuple(sorted(t for l, t in p))] += n
        assert expected == actual
        starts = Counter((256 * i - 16768 + 64 * r // 3) % 11 for i in range(66, 110))
        assert all(starts[i] == 4 for i in range(11))
    assert 22 * 6144 - 15 * 256 + 171 == 131499


@cache
def options2(row, k):
    data = []
    for w in product(range(3), repeat=len(row)):
        h = [entropy(l) + 256 * s for l, t, s in row]
        hm = [[0, min(m, 32768), m][a] for m, a in zip(h, w)]
        excess = max(0, sum(hm) - k)
        free = max(0, k - sum(hm))
        z = []
        for (l, t, s), u, v, a in zip(row, hm, h, w):
            add = min(free, v - u)
            free -= add
            z.append((l, 32768 * a - (32 * words(t) - v + u + add)))
        data.append((32768 * sum(w) - sum(y for l, y in z), z, excess))
    return data


newcuts = [tuple(10 * x for x in c) for c in cuts] + [
    (239, 0, 0, 0, 0, 0, 0, 14, 50, 67),
    (180, 0, 0, 0, 0, 0, 0, 8, 29, 66),
    (179, 0, 0, 0, 1, 1, 1, 7, 29, 66),
    (181, 0, 0, 0, 1, 1, 1, 6, 28, 65),
    (178, 0, 0, 0, 0, 0, 0, 4, 24, 59),
]


def dual(rows, k, v, cut):
    a, *b = cut
    b += [100] * (12 - len(b))
    assert a >= 100 and sorted(b) == b and 0 <= min(b) <= max(b) <= 100
    g = 100
    normal = 0
    diff = []
    for p, n in rows.items():
        entries = [
            (100 * d + sum(b[l] * z for l, z in w), e) for d, w, e in options2(p, k)
        ]
        f = max(d - a * e for d, e in entries)
        r = max(d - g * e for d, e in entries)
        normal += n * f
        diff += [r - f] * n
    heavy = g * v + (a - g) * (k + 323) + sum(sorted(diff)[-2:])
    noheavy = a * (k + 6315)
    return (normal + max(heavy, noheavy)) // 3200


def staircase(rows, step, v, stop):
    last = 190464
    while last > stop:
        k = bound(last, 11 - step) + 163
        low = min(dual(rows, k, v, c) for c in newcuts)
        assert low < last
        last = low
    return last


if __name__ == "__main__":
    layout()
    print(staircase(p0, 8, 131499, 28360))
