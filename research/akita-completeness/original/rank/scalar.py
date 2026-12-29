from fractions import Fraction as F

assert __debug__


def span(a, b):
    return set(range(a, b))


J = span(64, 116) | span(180, 244)
for b in range(7):
    for r in range(4):
        even = range(180, 208, 2)
        C = {128 * r + j // 2 for j in even}
        W = J - {c - 256 * (b % 2) for c in C} - {j + 1 for j in even}
        assert set(even) <= W and not W & (span(49, 56) | span(133, 140))
        assert len(W) >= 88
    for s in [4, 5, 6]:
        U = {256 * s + j - 1108 for j in J if 0 <= 256 * s + j - 1108 < 672}
        assert len({i // 7 for i in U}) <= 20
        assert sum(i % 7 != 6 for i in U) >= 80
for b, cut in [
    (1, span(70, 108) | span(192, 240)),
    (3, span(66, 108) | span(184, 244)),
]:
    B = {256 * b + j - 672 * (b == 3) for j in cut}
    A = {
        256 * s + j - 1108
        for j in cut
        for s in [4, 5, 6]
        if 0 <= 256 * s + j - 1108 < 672
    }
    assert not {i // 7 for i in A} & {i // 7 for i in B}
    print("outer", b, len(cut), len({i // 7 for i in B}), sum(i % 7 != 6 for i in B))


def pick(b, r):
    W = span(0, 128)
    cells = set()
    pairs = []
    for _ in range(13):
        options = []
        for j in range(0, 128, 2):
            c = 64 * r + j // 2
            for s in [4, 5, 6]:
                p = 256 * s + c - 1108
                if j not in W or j in cells or not 0 <= p < 672 or p % 7 == 6:
                    continue
                X = W - {j + 1, c - 128 * (b % 2), p - 128 * b, p + 672 - 128 * b}
                if (cells | {j}) <= X:
                    options.append((len(X), -j, -s, X))
        _, j, s, W = max(options)
        cells.add(-j)
        pairs.append((-j, -s))
    return W, pairs


for b in range(8):
    for r in range(4):
        W, pairs = pick(b, r)
        assert len(W) >= 89
        for j, s in pairs:
            c = 64 * r + j // 2
            p = 256 * s + c - 1108
            assert (
                j in W
                and not {j + 1, c - 128 * (b % 2), p - 128 * b, p + 672 - 128 * b} & W
            )
        print("z4", b, r, len(W), pairs)
    for s in [4, 5, 6]:
        Y = {128 * s + j - 560 for j in range(128) if 0 <= 128 * s + j - 560 < 336}
        assert len({i // 6 for i in Y}) <= 23
        assert sum(i % 6 != 5 for i in Y) >= 65
assert F(5, 4) ** 128 < 2**42
for a, b, k, r, n in [
    (704, 1216, 128, 4, 0),
    (1152, 1600, 512, 4, 0),
    (896, 1344, 256, 5, 20),
    (2688, 4736, 384, 1, 0),
    (1152, 1536, 512, 5, 16),
    (832, 1152, 256, 6, 23),
]:
    for rank, h in [(a, 64), (b, 128)]:
        assert (rank - k) * r - 42 * n - 32 * h >= 256
assert 14 * 320 - 4096 >= 256 and 13 * (400 - 42) - 4096 >= 256
assert (9 + 1 + 24 + 7 * 3 + 7 + 2 + 8 * 3) * 2 * 3 + 4096 * 2 * (28 + 32) < 2**20
