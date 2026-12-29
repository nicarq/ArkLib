from collections import Counter
from functools import cache
from itertools import product
from math import comb

assert __debug__


def spaces():
    for p in range(63):
        at = [k for k in range(6) if p >> k & 1]
        free = [[j for j in range(i) if not p >> j & 1] for i in at]
        for indices in product(*(range(1 << len(x)) for x in free)):
            vectors = [0]
            for i, places, mask in zip(at, free, indices, strict=True):
                base = (1 << i) + sum(
                    1 << j for k, j in enumerate(places) if mask >> k & 1
                )
                vectors += [v ^ base for v in vectors]
            yield 6 - len(at), set(vectors)


def block(v):
    def turn(i):
        return ((v << i) | (v >> (8 - i))) & 63

    return (turn(0), turn(4), *(turn(j) ^ turn(8 - j) for j in (1, 2, 3)))


@cache
def types():
    data = [(v.bit_count(), block(v)) for v in range(256)]
    counts = Counter()
    for d, s in spaces():

        def out(x, s=s):
            a, b, c, e, f = x
            return (
                (a not in s)
                + (b not in s)
                + 2 * ((c not in s) + (e not in s) + (f not in s))
            )

        hist = Counter((w, out(x)) for w, x in data)
        counts[d, tuple(sorted(hist.items()))] += 1
    assert sum(counts.values()) == 2824
    assert len(counts) == 958
    return counts


def fixed(poly):
    b = [poly[0] ** 16]
    for n in range(1, 32):
        z = sum((17 * i - n) * poly[i] * b[-i] for i in range(1, min(8, n) + 1))
        k, r = divmod(z, n * poly[0])
        assert r == 0 and k >= 0
        b.append(k)
    return b[-1]


def group(hist, x):
    a = [0] * 9
    for (i, j), weight in hist:
        a[i] += weight * (x**j << 5 * (8 - j))
    return fixed(a)


@cache
def values():
    data = []
    for (d, hist), n in types().items():
        assert group(hist, 32) == comb(128, 31) << 640
        data.append((d, n, [group(hist, x) for x in range(6, 32, 2)]))
    return data


@cache
def costs(m):
    return [
        (d, n, [(j, g**m) for j, g in zip(range(6, 32, 2), gs, strict=True)])
        for d, n, gs in values()
    ]


@cache
def price(m, k):
    def term(d, n, a):
        t = k * d - 1

        def bill(j, g):
            scale = 5 * t + 220 - 738 * m
            return ((n * g) << max(scale, 0)) // (j**t << max(-scale, 0)) + 1

        return min(bill(j, g) for j, g in a)

    return 128 * sum(term(*a) for a in costs(m))


def validate():
    from packlaw import checks

    for b, (k, h) in checks.items():
        for m, l in ((5, k), (6, h)):
            if l:
                assert price(m, l) < 1 << (220 - b), (b, m, l)
        print(b, k, h)


if __name__ == "__main__":
    validate()
