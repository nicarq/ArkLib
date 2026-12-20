import random
from collections import Counter
from fractions import Fraction
from itertools import product

Q = 2**32 - 99


def shifts():
    for n in (128, 256, 2048):
        for p in range(n):
            if p % 128 >= 64:
                continue
            for h in (0, 1, n // 2 - 1, n // 2, n - 1):
                big = p + h
                shifted = p + h + 64
                assert shifted < 2 * n - 1
                assert shifted - 64 == big
                assert (big >= n) == (shifted >= n + 64)
                if n == 2048:
                    k, v = divmod(shifted, n)
                    assert ((v - 64) % n) == (big % n)
                    assert (k + (v < 64)) % 2 == big // n
                    if big % n < 1024 - 64:
                        assert v < 1024
    support = Counter()
    for pos in range(5 * 256):
        support[pos // 6] += 1
    assert {k for k, v in support.items() if v != 6} == {213}
    print("shift and truncated shift identities checked at all left coordinates")


def subcubes():
    powers = [
        (4, 5),
        (1, 3),
        (0, 4),
        (4, 6),
        (0, 3),
        (0, 3),
        (0, 3),
        (0, 4),
        (0, 4),
        (0, 4),
    ]
    mapping = {}
    for label in range(1024):
        for slot in range(11):
            row, k = divmod(16768 + label * 11 + slot, 256)
            mapping[row, k] = (slot, label)
    ranges = {}
    for cell in range(15360, 15360 + 416):
        row = (cell - 12288) // 32
        ranges.setdefault(row, set()).add(cell // 16 - 960)
    for a, (p, q) in enumerate(powers):
        candidates = []
        for i in (0, 5):
            seed = range(i, i + 6)
            rows = [
                r
                for r, ks in ranges.items()
                if min(ks) >= 4 and all((64 * a + k) % 11 in seed for k in ks)
            ]
            groups = {(64 * a + k) // 11 for r in rows for k in ranges[r]}
            if len(groups) == 2:
                candidates.append((i, rows))
        assert candidates
        passed = False
        for i, rows in candidates:
            graph = {}
            for r in rows:
                edges = []
                for t in range(256):
                    if t & ~(1 << p | 1 << q):
                        continue
                    u, _ = mapping[r, t]
                    if u not in range(i, i + 6):
                        edges.append(u)
                assert len(edges) == len(set(edges))
                graph[r] = set(edges)
            if len(graph) != 5:
                continue
            while graph and min(map(len, graph.values())) == 1:
                r = min(graph, key=lambda v: len(graph[v]))
                edge = graph.pop(r)
                for v in graph.values():
                    v.difference_update(edge)
            if not graph:
                passed = True
        assert passed
    print("ten independent four-tap tests by leaf deletion on physical cells")


def digits(n):
    values = []
    for _ in range(11):
        d = (n + 4) % 8 - 4
        values.append(d)
        n = (n - d) // 8
    assert n == 0 and abs(values[-1]) <= 2
    return values


def reconstruct():
    rng = random.Random(29915)
    positive = {}
    negative = {}
    carries = {}
    for g in range(8):
        for t in range(256):
            x = rng.randrange(-(Q // 2), Q // 2 + 1)
            if t in (0, 255):
                x = Q // 2 if t == 0 else -(Q // 2)
            c = 0
            for d, (a, b) in enumerate(zip(digits(x), digits(-x))):
                slot, plane = divmod(11 * g + d, 8)
                pos = plane * 256 + t
                positive[slot, pos] = a
                negative[slot, pos] = b
                c = (c - a - b) // 8
                carries[slot, pos] = c
            assert c == 0
    for start in [0, 5]:
        known = set(range(start, start + 6))
        supplied = {
            (u, t): carries[u, 1792 + t]
            for u in set(range(10)) - known
            for t in range(256)
        }
        assert len(supplied) == 256 * (4 + (start == 5))
        inferred = {}

        def add(u, j, l, inferred=inferred, supplied=supplied):
            pos = 16 * j + l
            plane, t = divmod(pos, 256)
            if (8 * u + plane) % 11 == 0:
                before = 0
            elif plane:
                before = inferred[u, pos - 256]
            elif (u - 1, t) in supplied:
                before = supplied[u - 1, t]
            else:
                before = inferred[u - 1, 1792 + t]
            z = positive[u, pos]
            opposite = (before - z + 4) % 8 - 4
            assert opposite == negative[u, pos]
            inferred[u, pos] = (before - z - opposite) // 8

        for u in sorted(known):
            for j, l in product(range(128), range(16)):
                add(u, j, l)
        for j, u, l in product(range(128), set(range(11)) - known, range(16)):
            add(u, j, l)
        assert inferred == carries
    print("all 22,528 signed digits replayed with each carry schedule")


def collisions():
    prime = 97

    def signed(d, incoming, sign):
        return d if sign == 1 else (incoming - d + 4) % 8 - 4

    worst = 0
    for s0, s1, s2, s3 in product((-1, 1), repeat=4):
        for c0, c1 in product(range(2), repeat=2):
            multiplicity = Counter()
            for t in range(prime):
                v = 1 - t
                if (s0 * s3 * v * v - s1 * s2 * t * t) % prime == 0:
                    continue
                by_value = {}
                for a, b in product(range(-4, 4), repeat=2):
                    x = (v * signed(a, c0, s0) + t * signed(b, c1, s1)) % prime
                    y = (t * signed(a, c0, s2) + v * signed(b, c1, s3)) % prime
                    by_value.setdefault((x, y), []).append((a, b))
                for values in by_value.values():
                    for value in values:
                        multiplicity[value] += len(values) - 1
            worst = max(worst, max(multiplicity.values()))
    assert 0 < worst <= 2 * 8 * 2 * 2
    print(
        f"small-field alternative count {worst} <= {2 * 8 * 2 * 2} with one lane, two slots"
    )


def independent_price():
    def choose(n, k):
        p = 1
        for j in range(k):
            p = p * (n - j) // (j + 1)
        return p

    assert (Q - 1) ** 10000 > 2**319999 and 10**2 < 2**7
    for f1, f2 in product(range(5), repeat=2):
        for y, z in product(range(2), repeat=2):
            t = f1 + f2 + y + z
            e = f1 + f2 + max(y, z)
            if not e:
                continue
            size = 7163 if e == 1 else 4095 + 7 * 511 + 255 + 1024 * t
            overhead = 64 if e == 1 else 0
            pattern = 4096 + 4 * size
            half = 2049 + 8 * ((size + overhead) // 2)
            assert (
                max(pattern, half) + 1 + (8192 if e > 1 else 0) + 47
            ) * 10000 + 35000 < (1024 * e + 1) * 319999
    assert 2 * 255 * 13 < 770 * 12
    mask = Fraction(choose(256, 128), 2**253) ** 64
    binom_tail = Fraction(choose(1024, 255) * 12**255 * 13**769, 25**1024) * 2
    assert mask + 64 * binom_tail + Fraction(1, 2**128) < Fraction(1, 2**83)
    d = 5628
    cards = (
        choose(d + 126, 127) * 2 ** (4 * (d + 127))
        + choose(d // 2 + 62, 63) * 2 ** (1 + 8 * (d // 2 + 63))
        + 1
    )
    assert cards < 2**23896
    for n in (4, 5):
        count = 8 ** (6 * 2048) * (2 * 5) ** (n * 256) // 8 ** (n * 256)
        assert cards * count * 2 ** (128 * 33 + 139) < Q**2048
    total = Fraction(1, 2**47) + Fraction(1, 2**83) + Fraction(1, 2**3800)
    total += Fraction(4 * 15**16 + 400, Q**4) + Fraction(10, 2**139)
    total += Fraction(10 * 5 * (5 * 8 + 4) * 8**16 * 2**64, (2**33 - 1) * Q**4)
    assert total * 251 * 10**12 < 4 * 250
    print("independent rank, collision and mass computations pass")


if __name__ == "__main__":
    shifts()
    subcubes()
    reconstruct()
    collisions()
    independent_price()
