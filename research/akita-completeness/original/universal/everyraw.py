from functools import cache
from itertools import combinations

assert __debug__
q = 2**32 - 99
assert q**1024 > 2**32767


@cache
def cap(n, g):
    return max(a for a in range(51) if 32767 * a - 6144 * (n - (a + g + 1) // 2) < 500)


def check(row):
    indices = range(4 + 8 * (row - 16), 13 + 8 * (row - 16))
    middle = set(indices[1:-1])
    touch = {}
    whole = {}
    for t in indices:
        a = t * 256 - 16768
        touch[t] = set(range(max(0, a // 11), 1 + (a + 255) // 11))
        whole[t] = set(range(max(0, (a + 10) // 11), (a + 256) // 11))
    union = set().union(*touch.values())
    assert len(union) <= 211

    def bound(K):
        others = set(indices) - set(K)
        J = set().union(*(touch[t] for t in K))
        rest = union - J - set().union(*(whole[t] for t in others))
        for g in range(2 * len(J) + 1):
            gains = [cap(len(J | touch[t]) + len(K), g) for t in others]
            b = g + sum(gains) + 2 * len(rest)
            if len(K) == 1 and b >= 96:
                assert b == 96 and min(gains) >= 4
            yield b

    first = [max(bound((i,))) for i in middle]
    assert min(first) < 96 and max(first) <= 96
    results = [max(first)]
    for k in range(2, 9):
        r = max(
            max(bound(K)) for K in combinations(indices, k) if middle.intersection(K)
        )
        assert r < 48 * (k + 1)
        results.append(r)
    available = {
        g
        for g in union
        if sum(
            16768 + 11 * g + j in range(indices[1] * 256, indices[-1] * 256)
            for j in range(11)
        )
        <= 1
    }
    if row == 23:
        assert len(available) <= 23
        print(row, results, len(available))
        return
    assert len(available) <= 48
    assert sum(bool(touch[t] & available) for t in indices) <= 3
    for i in (indices[0], indices[-1]):
        assert len(touch[i] & available) <= 24
        assert len((touch[i] - whole[i]) & available) <= 2
        assert len(available - whole[i]) <= 26
    print(row, results, len(available))


for row in range(23, 29):
    check(row)
for h in range(1, 11):
    d = 8 * h - 1
    assert max(4096 * d + 2049, 8192 * (d // 2) + 4096) + 1 <= 32767 * h - 2000
for rank in range(54, 97):
    assert 32767 * (rank - 52) - 6144 * (rank - 48 + 1) > 500
assert 32767 * 20 - 6144 * 5 > 500
assert 32767 * (96 - 52) - 6144 * (48 + 8) > 500
assert 6 * (10 + 2) < 2 ** (500 - 320)
