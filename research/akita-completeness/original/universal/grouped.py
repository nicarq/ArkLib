from collections import Counter
from fractions import Fraction as Q

from late import MODULUS, UNIT, lower, moment

assert __debug__

q = MODULUS
raw = tuple(range(16, 23))
openings = (12, 13)


def tile(row, band):
    return ((3312 + 8 * (10 * row + band)) % 512) // 8


def layout():
    assert 110 * 32 + 12288 == 15808
    for r in openings:
        assert {
            i // 32 for i in range(1024 * r - 12288, 1024 * (r + 1) - 12288)
        } == set(range(32 * (r - 12), 32 * (r - 11)))
    for r in raw:
        start = 1024 * r - 15808
        assert divmod(start, 128) == (4 + 8 * (r - 16), 64)
        assert (start + 1023) // 128 <= 60
        assert all(
            n in (64, 128)
            for n in Counter(j // 128 for j in range(start, start + 1024)).values()
        )
        assert start % 8 == 0
    groups = {}
    for r in raw:
        for b in range(10):
            t = tile(r, b)
            k = (r - 16 + b // 4) % 7
            assert t not in groups or groups[t] == k
            groups[t] = k
    assert sorted(groups) == list(range(64))
    assert sorted(Counter(groups.values()).values()) == [6, 8, 10, 10, 10, 10, 10]
    for k in range(7):
        for b in range(10):
            r = [i for i in raw if groups[tile(i, b)] == k]
            assert len(r) == 1
            if b < 4:
                assert r == [16 + k]
            assert sum(groups[tile(i, b)] == k for i in openings) <= 1
    for t in range(64):
        b = [i % 10 for i in range(300) if (i + 30) % 64 == t]
        assert len(b) == len(set(b))
    print("groups by tile", *(groups[t] for t in range(64)))


def ranks():
    for d in (64, 1024):
        assert pow(q, d, 4 * d) == 1 and pow(q, d // 2, 4 * d) != 1
    assert 2 * 32**2 < q
    assert 33**2 < q
    d = 1024
    low = Q(q**64 * (33**2) ** (d + 128), q**d)
    high = Q(q**64, q**d)
    assert 7 * (8 * low + 12 * high) < Q(1, 2**18000)
    print("rank exception < 2^-18000")


def energy():
    count = 90
    rate = Q(361, 10**5)
    cutoff = 3896000
    groups = 7
    mg = moment(count, 16, 8, rate)
    assert mg < lower(rate * cutoff - 112 * groups)
    density = Q(2**32, q) ** (128 * count)
    assert density < Q(1001, 1000)
    assert density * UNIT / lower(Q(112)) + Q(1, 2**18000) < Q(1, 2**161)
    print("energy cutoff", cutoff, "tail < 2^-161")


if __name__ == "__main__":
    layout()
    ranks()
    energy()
