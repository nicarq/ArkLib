from collections import Counter
from math import comb

from otherend import few, many
from rich import cost

from middle import entropy, geometry, words

assert __debug__


def layouts():
    for r in [1, 4, 10]:
        c = range(64 * r // 3, (64 * r + 63) // 3 + 1)
        assert len(c) == 22 and (64 * r) % 3 == 1 and (64 * r + 63) % 3 == 1
        rows = range(66, 110) if c.start < 128 else range(65, 109)
        result = Counter()
        for i in rows:
            s = 256 * i - 16768
            cells = []
            for g in {(s + j) // 11 for j in c}:
                l = sum((s + j) // 11 == g for j in list(c)[1:])
                t = sum((s + j) // 11 == g for j in c)
                cells.append((l, t))
            result[tuple(sorted(cells))] += 1
        assert result == geometry(2)
        assert sum(n for p, n in result.items() if any(1 <= l <= 6 for l, t in p)) == 36
        top = max(sum(words(t) for l, t in p if l) for p in result)
        assert cost((top + 1024 + min((top + 1024) // 4, 4608)) // 10) + 170 < 5887
        assert 30 * 5888 - 1 > 129024 + 3 * 9000


def energy():
    total = 0
    for d in range(32):
        for s in range(32 - d):
            b = 2 * (31 - d - s)
            n = comb(128, d) * comb(128 - d, b) * 2**b
            count = comb(b, b // 2) * comb(128 - d - b, s) * 2 ** (s + d)
            total += n * count**2
    assert total < 2 ** (4 * 129 - 174)
    assert 174 + 129 > 2 * 151


def budgets():
    assert 44 / 128 + 1 / 4 < 1 - 1 / 4
    assert 44 / 128 + 2 / 4 < 1 - 1 / 8
    assert 127 * 3 <= 640
    assert 383 + 3 * 128 < 8 * 128
    assert 640 + 3 * 128 == 8 * 128
    assert 640 - 384 == 2 * 128
    assert 8 * 255 + 4 * 256 < 3 * 1024
    assert 4 * 511 < 2 * 1024
    assert 3 * 511 + 2 * 255 < 2 * 1024


if __name__ == "__main__":
    layouts()
    energy()
    budgets()
    for a in range(1, 1 + (36909 + 4608) // 10):
        K = cost(a)
        m = next(t for t in range(1, 12) if entropy(t) >= 2 * K + 450)
        assert m <= 7
        many(a, K, m, 158)
        few(a, K, m, 158, 38)
    print("one band on rows 1, 4 and 10")
