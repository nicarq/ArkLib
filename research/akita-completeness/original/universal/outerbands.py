from collections import Counter
from fractions import Fraction as Q

from grouped import q, tile

assert __debug__

opening = {14, 15}
fixed = {12, 13, *range(16, 23)}
response = set(range(12))
tail = set(range(23, 30))
fresh = opening | response | tail


def check():
    assert fresh.isdisjoint(fixed) and fresh | fixed == set(range(30))
    assert len(fresh) == 21
    states = Counter()
    for t in range(64):
        affected = [(r, b) for r in range(30) for b in range(10) if tile(r, b) == t]
        n = 4 if 10 <= t < 30 else 5
        assert len(affected) == n
        high = sum(r in fresh and b >= 4 for r, b in affected)
        states[n, high] += 8
    print("columns by total and fresh", sorted(states.items()))
    assert sum(h * m for (n, h), m in states.items()) == 126 * 8
    assert 2400 == 300 * 8 and (3312 + 2400 + 4 * 64) == 5968
    ranges = []
    for r in sorted(tail):
        slots = set(range(r * 1024, (r + 1) * 1024)) & set(range(24128, 29888))
        assert len(slots) == {23: 448, 29: 192}.get(r, 1024)
        ranges.append(slots)
    assert len(set.union(*ranges)) == sum(map(len, ranges)) == 45 * 128
    assert 4 * (192 * 64 - 511 - 29 * 128) - 4096 > 27000
    for r in response:
        cells = {u for u in range(39, 61) if (64 * r + u) % 3 == 0}
        assert len(cells) >= 7
        for u in cells:
            c = (64 * r + u) // 3
            assert 3 * c == 64 * r + u
            assert 16768 <= 256 * 96 + c < 28032
            assert all(not 129 <= (64 * j + u) // 3 <= 140 for j in response)
            assert all((64 * j + v) // 3 != c for j in response - {r} for v in cells)
            assert 15 * 1024 + 16 * u >= 15808
    d = 511 + 64 * (len(response) - 1 + len(opening) + len(fixed))
    assert (33**2) ** d * q**64 * 2**3600 < 2 ** (7 * (2 * 2048 - 512))
    assert 64 + 28 // 2 == 78 and 96 - 78 - 6 == 12
    assert 109 - 96 - 4 == 9
    assert 4 * (9 * 32 * 64 - 511 - 10 * 128) - 4096 > 62000

    def p(n):
        return Q(1, 1 << n)

    assert 6 * len(fresh) * 4096 * 8 < 1 << 23
    assert p(737) + p(182) + 4 * p(178) + (1 << 23) * p(3600) < p(175)
    print("simultaneous conditional rank loss < 2^-175")


if __name__ == "__main__":
    check()
