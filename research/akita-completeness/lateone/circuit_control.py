from collections import Counter
from itertools import combinations, product

from circuits import upper_pair, widths


def physical():
    count = 0
    for block in range(23, 29):
        labels = [
            [((8 * block - 124 + i) * 256 + j - 16768) // 11 for j in range(256)]
            for i in range(9)
        ]
        for size in (2, 3):
            for selected in combinations(range(9), size):
                pieces = Counter(zip(*(labels[i] for i in selected)))
                assert list(pieces.values()) == widths(block, selected)
                keys = list(pieces)
                for x, y in zip(keys, keys[1:]):
                    assert sum(a != b for a, b in zip(x, y)) == 1
                count += 1
    print("physical column reconstructions", count)


def partitions(available):
    if not available:
        yield ()
        return
    head = min(available)
    for rest in partitions(available - {head}):
        yield rest
        yield (frozenset({head}),) + rest
        for i in range(len(rest)):
            yield rest[:i] + (rest[i] | {head},) + rest[i + 1 :]


def far(i, j):
    return (256 * (i - j)) % 11 not in (0, 1, 10)


def supports():
    count = Counter()
    for classes in partitions(frozenset(range(9))):
        if len(classes) < 2:
            continue
        if len(classes) == 2:
            if min(2 * len(C) - len(C & {0, 8}) for C in classes) >= 6:
                assert all(
                    any(3 <= (256 * (i - j)) % 11 <= 8 for i, j in combinations(C, 2))
                    for C in classes
                )
                count["two independent"] += 1
            continue
        if len(classes) <= 6 and any(len(C) == 1 for C in classes):
            count["singleton"] += 1
            continue
        if any(
            far(x, y) and far(x, z) and far(y, z)
            for triple in combinations(classes, 3)
            for x, y, z in product(*triple)
        ):
            count["separated"] += 1
            continue
        assert len(classes) == 3 and all(len(C) == 2 for C in classes)
        assert any(C & {0, 8} for C in classes)
        count["endpoint"] += 1
    assert count["endpoint"] == 5
    print("direct support partitions", dict(count))


def normalization():
    column = tuple(product(range(3), repeat=4))
    normalized = [v for v in column if v[0] == 1]
    values = [
        [sum(a * b for a, b in zip(v, x)) % 3 for v in normalized] for x in column
    ]
    count = Counter()
    for prior in values:
        admissible = [i for i, v in enumerate(prior) if not v]
        if not admissible:
            continue
        for x, y in product(values, repeat=2):
            image = Counter((x[i], y[i]) for i in admissible)
            assert len(set(image.values())) == 1
            if len(image) == 9:
                assert image[0, 0] * 9 == len(admissible)
            count[len(image)] += 1
    assert min(count[1], count[3], count[9]) > 0
    print("normalized systems over three elements", dict(count))


def costs():
    total = 0
    for q in range(2, 104):
        largest = 0
        for d, r, short in product((3, 4, 5), range(51), range(3)):
            if short > r:
                continue
            ordinary = short + d * max(0, r - short - 1)
            if ordinary >= q:
                continue
            if d == 3 and r > 26:
                t = r - 26
                if 8 * t + 3 * max(0, r - short - 2 * t) + short >= q:
                    continue
            largest = max(largest, r)
        assert largest <= upper_pair(q)
        assert 2 * largest + (5 * (q - 1) + 17) // 11 < q + 14
        total += 1
    print("matched-edge costs", total)


if __name__ == "__main__":
    physical()
    supports()
    normalization()
    costs()
