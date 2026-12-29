from fractions import Fraction as Q
from math import gcd

assert __debug__
q = 2**32 - 99
assert 2816 + 22528 + 22528 + 2816 == 50688
assert 32 * 2048 < 50688 + 8 * 2048 and 50688 + 32 * 2048 < 57 * 2048
assert 28032 + 67 <= 110 * 256
assert (Q(256, q)) ** 256 < Q(1, 2**6100)


def geometry():
    for j in range(32, 96):
        assert j + 120 >= 128 and j + 120 < 216
        for k in [j, j + 120]:
            assert k < 256 <= k + 220 < 1408 or k < 36 and k + 275 >= 256
            assert (k + 220) % 55 == k % 55
        assert j % 30 == (j + 120) % 30
        for b in (0, 27):
            assert (b + j // 8 + 15) < 55
    assert 15 * 8 == 120 and 27 * 8 == 216 and 28 * 8 == 224
    assert len({i % 11 for i in range(75, 96)}) == 11
    assert {j - 8 for j in range(32, 75)} == set(range(24, 67))
    for j in range(75, 96):
        assert j - 8 >= 67 and (j + 120) // 2 <= 107
    assert len({j % 30 for j in range(224, 254)}) == 30
    assert gcd(11, 120) == 1 and (224 - 254) % 11 != 0
    assert (224 % 11, 254 % 11, (-128) % 11) == (4, 1, 4)
    assert [divmod(i, 11) for i in range(56, 64)] == [(5, j) for j in range(1, 9)]
    assert [i % 11 for i in [*range(48, 56), *range(64, 72)] if i // 11 == 5] == [
        0,
        9,
        10,
    ]
    assert Q(320, q) ** 256 < Q(1, 2**6000)


def connected():
    pairs = {*range(88, 100), *range(48, 60)}
    free = set(range(40, 120)) - set(range(80, 88))
    vertices = list(range(41))

    def find(i):
        while vertices[i] != i:
            i = vertices[i]
        return i

    for j in sorted(free - pairs):
        a, b = find(j % 30), find(30 + j % 11)
        vertices[a] = b
    assert len(set(map(find, range(41)))) == 1
    for j in pairs:
        if j >= 88:
            assert 55 + j // 8 + 22 == 82 + (j - 40) // 8
            assert j % 8 == (j - 40) % 8
    for j in free:
        assert j >= 40 and j < 120
        assert 20 <= j // 2 < 60
        assert j + 220 >= 256
        a, b = 55 + j // 8, 82 + j // 8
        assert 60 <= a <= 69 and a != 65 and 87 <= b <= 96
        if a >= 66:
            assert 66 <= a <= 69
        if 88 <= b <= 89:
            assert j in range(48, 64)
    for i in range(88, 100):
        seen = []
        for j in free:
            for t in (55, 82):
                r = t + j // 8
                if r >= 66 and r % 11 == (55 + i // 8) % 11 and j % 8 == i % 8:
                    seen.append((t, j))
        assert sorted(seen) == [(55, i), (82, i - 40)]
    assert len(pairs) * 4 == 96


def price():
    h = sum(Q(4 * 2 ** (32 * (3 * r - 1)), 2 ** (4 * 92 * r)) for r in range(1, 256))
    h += Q(2 ** (32 * 1022), 2 ** (4 * 92 * 256))
    assert Q(2**32, q) ** (2048 * 11) < Q(101, 100)
    assert h * Q(101, 100) < Q(1, 2**301)


if __name__ == "__main__":
    geometry()
    connected()
    price()
    print("Repeated lifts and B price < 2^-301")
