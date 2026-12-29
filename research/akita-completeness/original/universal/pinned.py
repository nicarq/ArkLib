from math import comb

from recovery import geometry, trials
from shape import geometry as baseline

assert __debug__
P = set(range(4, 12))
q = 2**32 - 99


def pins():
    matching = {}

    def add(j, seen):
        for t in range(1, 33):
            if t in seen:
                continue
            c, d = divmod(256 * t + j, 6)
            if d > 2 or (d and c % 5 == 4):
                continue
            seen.add(t)
            if t not in matching or add(matching[t], seen):
                matching[t] = j
                return True
        return False

    for j in sorted(P):
        assert add(j, set())
    assert set(matching.values()) == P
    pivots = {}
    for t, j in matching.items():
        c, d = divmod(256 * t + j, 6)
        assert 5 <= c < 1408 and c not in pivots
        pivots[c] = (1, 8, -64)[d]
    for c, a in pivots.items():
        for z in [-2, -1, 0, 1, 2]:
            x = z * a
            for i in range(6):
                digit = (x + 4) % 8 - 4
                x = (x + 4) // 8
                t, j = divmod(6 * c + i, 256)
                assert not digit or matching[t] == j and abs(digit) == abs(z)
            assert x == 0
    assert max(abs(x) for x in pivots.values()) <= 64
    assert max([0] + [abs(x) for c, x in pivots.items() if c % 5 == 4]) <= 1
    assert 128**4 + 64 * sum(128**j for j in range(4)) < q // 2
    assert 128**4 + 64 * sum(128**j for j in range(4)) < 63 * sum(
        128**j for j in range(5)
    )
    assert baseline(29, 0)[0] == P
    print("isolated native pivots", sorted(pivots.items()))


def minors():
    assert 34 * 256 <= 1451 * 6 and 1489 * 6 // 256 == 34 and 1536 * 6 == 36 * 256
    support = {
        t: {6 * c % 256 for c in range(1451, 2560) if (6 * c) // 256 == t and c != 1536}
        for t in range(34, 60)
    }
    assert support[34].isdisjoint(support[35])
    for r, b in trials():
        W, C, _ = geometry(r, b)
        assert W.isdisjoint(P)
        used = set()
        for t in sorted(support, key=lambda t: len((support[t] & C) - P)):
            j = min((support[t] & C) - P - used)
            c = (256 * t + j) // 6
            assert 6 * c == 256 * t + j
            if t >= 36:
                assert 1 <= c - 1536 < 1024
            used.add(j)
        assert len(used) == 26
    assert 4096 * 2 * len(trials()) * comb(24, 2) * 2**228 < 2**256
    print("84 minor certificates")


if __name__ == "__main__":
    pins()
    minors()
