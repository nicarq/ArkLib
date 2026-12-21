from collections import Counter


def windows(h):
    return frozenset((15808 + 128 * h + 64 * e) // 1024 for e in range(2)) - {29}


def available(i):
    start = 16768 + 11 * i
    return frozenset(
        b
        for u in range(11)
        for b, t in [divmod(3 * ((start + u) % 256), 64)]
        if t <= 61 and b in (0, 1, 2, 3, 4, 5, 10, 11)
    )


def height(i):
    return (16768 + 11 * i) // 256


def free(indices):
    busy = {11 * (i % 128) + j for i in indices for j in range(11)}
    return tuple(
        r
        for r in range(4, 10)
        if all(
            64 * r + 2 * (height(i) - 96) + j not in busy
            for i in indices
            for j in range(2)
        )
    )


def branches():
    for h in range(65, 96):
        yield tuple(sorted(windows(h) | {14})), ()
    yield (27, 28), ()
    late = [i for i in range(1024) if not windows(height(i))]
    for j in (27, 28):
        rows = [i for i in range(1024) if height(i) >= 96 and windows(height(i)) == {j}]
        for b in sorted(set.union(*(set(available(i)) for i in rows + late))):
            yield (j, b), ()
        indices = [i for i in rows if not available(i)]
        if j == 27:
            assert len(indices) == 28
            assert all(
                11 * (i % 128) + 10 < 384 or 11 * (i % 128) >= 640 for i in indices
            )
            for i in indices:
                triples = [3 * ((16768 + 11 * i + u) % 256) for u in range(11)]
                b = min(t // 64 for t in triples if t % 64 <= 61)
                assert 6 <= b <= 9
                yield (j,), ((15, free(indices)), (b, (6, 7, 8, 9)))
        else:
            yield (j,), ((15, free(indices)),)
    assert late == list(range(1013, 1024))
    assert all(0 in available(i) for i in late[:2])
    assert free(late) == tuple(range(4, 10))
    assert all(32 <= (16768 + 11 * i + 10) % 256 <= 127 for i in late[2:])
    assert min(11 * (i % 128) for i in late) >= 1287
    yield (0,), ((15, free(late)),)
    yield (), ((15, free(late)), (29, tuple(range(4, 10))))


def layouts():
    for b in range(16, 23):
        yield (12, b), ()
    for b in (0, 1, 2, 3, 4, 5, 23, 24, 25, 26, 27, 28):
        yield (12,), ((b, tuple(range(4, 10))),)
    for b in range(19, 23):
        for extra, rows in branches():
            blocks = tuple(sorted({13, b} | set(extra)))
            yield blocks, rows


def amounts(key):
    blocks, rows = key
    count = Counter((3312 + 80 * b + 8 * r) % 512 for b in blocks for r in range(10))
    count.update((3312 + 80 * b + 8 * r) % 512 for b, rs in rows for r in rs)
    return Counter(
        (int(j >= 80) + int(j >= 240) + int(j >= 272), k) for j, k in count.items()
    )


for k in range(256, 2560):
    a = 6 * k // 256
    b = (6 * k + 5) // 256
    intersection = windows(a) & windows(b)
    assert intersection and intersection <= set(range(16, 23))
    if k >= 1365:
        assert intersection <= set(range(19, 23))
    if k == 1365:
        assert (a, b, intersection) == (31, 32, {19})
    if k > 1365:
        assert a >= 32

assert all(height(i) <= 108 or available(i) for i in range(1024))
assert all(windows(height(i)) <= {27, 28} for i in range(1024) if height(i) >= 96)
assert all(11 * i // 8 >= 640 for i in range(1024) if height(i) >= 96)
assert all(
    0 <= t % 256 < 128 or t % 256 > 194
    for b in (0, 1, 2, 3, 4, 5, 10, 11)
    for t in [x // 48 for x in range(1024 * b, 1024 * (b + 1))]
)
