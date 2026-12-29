from fractions import Fraction as R
from math import comb, log2

from rawface import eta, q

assert __debug__


def extra():
    p = R(26, 100)
    walk = [1] + [0] * 7
    for _ in range(12):
        walk = [
            (1 - p) * v + p / 2 * (walk[i - 1] + walk[(i + 1) % 8])
            for i, v in enumerate(walk)
        ]
    x, y = walk[0], walk[4]
    assert x >= y
    loss = (2**98 * p**31 * (1 - p) ** 97) ** -12
    assert loss * (x + y) ** (128 - 57) * x**57 < R(1, 2**205)


def bound(v):
    assert 0 <= v <= 384
    d = (v + 127) // 128
    a = min(1, R(2) ** ([0, 4, 17, 119][d] - v))
    if v >= 313:
        a = min(a, R(1, 2**205))
    return a


def rank(m, k):
    mass = 0
    for d in range(3):
        for t, r in enumerate([0, 57, 89, 105, 113]):
            v = 128 * d + r
            bits = 8 * m * (k * (2 - d) + max(0, k - t))
            mass += bound(v) * R(1, 2**bits)
    return 12 * comb(16, m) * comb(4, k) * 2 ** (12 * k * (4 - k)) * mass


def pair():
    mass = 0
    for d in range(3):
        for r in range(128):
            free = max(0, (123 - r) // 8)
            bits = 4 * (15 * (2 - d) + free)
            mass += bound(d * 128 + r) * R(1, 2**bits)
    mass += bound(384)
    return 12 * 16 * 2 * 8**4 * mass


def prior():
    extra()
    assert (2 * 105) ** 4 < q
    assert eta**2048 < R(10001, 10000)
    return [R(10001, 10000) * a for a in (rank(11, 1), rank(8, 2), pair())]


def layout():
    for r in range(12):
        for c in range(256):
            if not 1024 * r <= 48 * c or 48 * c + 15 >= 1024 * (r + 1):
                continue
            donors = [
                u
                for u in range(16768, 28032)
                if u % 256 == c and (8 * (u - 16768)) % 11 <= 2
            ]
            assert len(donors) == 12
            for u in donors:
                assert len({(8 * (u - 16768) + t) // 88 for t in range(8)}) == 1
                assert all((8 * (u - 16768) + t) % 11 < 10 for t in range(8))
            assert (48 * c - 1024 * r) % 16 == 0
        assert any(
            1024 * r <= 48 * c and 48 * c + 15 < 1024 * (r + 1) for c in range(256)
        )
    for t, r in enumerate([0, 57, 89, 105, 113]):
        stop = [57, 89, 105, 113, 128][t] - 1
        assert (not 4 - t) or 8 * 2 ** (3 - t) + 8 <= 128 - stop


if __name__ == "__main__":
    layout()
    p = prior()
    print("opening ranks", [-log2(v) for v in p], -log2(sum(p)))
    assert sum(p) < R(1, 2**151)
