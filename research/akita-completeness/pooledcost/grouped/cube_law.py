from collections import Counter, defaultdict
from itertools import product
from math import gcd
from pathlib import Path

Q = 2**32 - 99
GAIN = {
    1: 689,
    2: 1205,
    4: 1844,
    6: 2197,
    8: 2425,
    10: 2593,
    12: 2729,
    14: 2843,
    16: 2941,
    18: 3027,
    20: 3104,
    22: 3174,
    24: 3238,
    26: 3296,
    28: 3350,
    30: 3400,
    32: 3447,
    34: 3491,
    36: 3533,
    38: 3572,
    40: 3609,
    42: 3644,
    44: 3678,
}


def center(n, q):
    return (n + q // 2) % q - q // 2


def histogram(xs, ys, q):
    t = [x + y for x, y in zip(xs, ys, strict=True)]
    base = min(t)
    assert all(a - base in (0, q) for a in t)
    count = t.count(base + q)
    w = sum(xs) - sum(ys)
    assert w % q == 0
    d = sum(center(x, 8) for x in xs) - sum(center(y, 8) for y in ys)
    return count, w // q, d


def check_toy(q):
    direct = Counter()
    for x, a, b, c in product(range(q), repeat=4):
        xs = [center(i, q) for i in (x, x + a + b, x + a + c, x + b + c)]
        ys = [center(i, q) for i in (x + a + b + c, x + c, x + b, x + a)]
        direct[histogram(xs, ys, q)] += 1
    grouped = Counter()
    pairs = defaultdict(list)
    for x, y in product(range(-(q // 2), q // 2 + 1), repeat=2):
        pairs[(x + y) % q].append((x, y))
    for options in pairs.values():
        for corners in product(options, repeat=4):
            xs, ys = zip(*corners, strict=True)
            if (sum(xs) - sum(ys)) % q == 0:
                grouped[histogram(xs, ys, q)] += 1
    assert direct == grouped and direct.total() == q**4
    assert all(
        w % 2 == k % 2 and abs(w) < 4 - min(k, 4 - k) and grouped[k, -w, -d] == n
        for (k, w, d), n in grouped.items()
    )
    print("toy modulus, cubes, histogram bins", q, direct.total(), len(direct))


def laws(source):
    seen = set()
    layers = Counter()
    roots = []
    with source.open() as f:
        for line in f:
            layer, s, *v = map(int, line.split())
            assert s > 0 and sum(v) == s and min(v) >= 0 and len(v) in (7, 8)
            layers[layer] += 1
            if layer == 0:
                roots.append(s)
            while not v[0]:
                v.pop(0)
            while not v[-1]:
                v.pop()
            h = gcd(*v)
            w = tuple(x // h for x in v)
            seen.add(min(w, w[::-1]))
    assert layers.keys() == set(range(10)) and len(roots) == 5
    assert sum(x * n for x, n in zip(roots, (1, 2, 8, 6, 8), strict=True)) == Q**4
    print("masses in five initial states", *roots)
    print("positive states per level", *(layers[i] for i in range(10)))
    print("distinct laws up to translation and reflection", len(seen))
    return seen


def limits(choices):
    best = {n: (0, 1) for n in GAIN}

    def test(n, p, q):
        x, y = best[n]
        if p * y > q * x:
            best[n] = (p, q)

    for v in choices:
        s = sum(v)
        test(1, max(v), s)
        w = [1]
        for n in range(2, 45, 2):
            t = [0] * (len(w) + len(v) - 1)
            for i, x in enumerate(w):
                for j, y in enumerate(v):
                    t[i + j] += x * y
            w = t
            assert 8 * (len(w) - 1) < Q
            test(n, sum(x * x for x in w), s**n)
    return best


def main():
    for q in (17, 19):
        check_toy(q)
    best = limits(laws(Path("corners.dat")))
    print("power, gain in thousandths, upper atom in billionths")
    for n, (p, q) in best.items():
        assert 0 < p < q
        a = p**1000 * 2 ** GAIN[n]
        assert a <= q**1000 < 2 * a
        print(n, GAIN[n], (10**9 * p + q - 1) // q)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    main()
