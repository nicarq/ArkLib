from fractions import Fraction as F
from math import log2

from guards import q

assert __debug__
bad_tiles = set(range(14, 22)) | {24, 25}
charge = 2558 + 1533 + 255 + 1022
affected = set(range(129, 141)) | {151, 152} | (set(range(184, 195)) - {191})


def tile(t, c):
    return (15808 // 16 + 8 * t + c) % 64


def slot(t, c):
    return 8 * (t - (55 if t < 82 else 82)) + c


def placement():
    for t in range(66, 109):
        assert any(tile(t, c) not in bad_tiles for c in range(1, 7))
    match = set()
    for t in range(66, 82):
        for c in range(1, 7):
            assert slot(t, c) == slot(t + 27, c)
            if all(tile(j, c) not in bad_tiles for j in (t, t + 27)):
                match.add(slot(t, c))
    assert len(match) == 64
    assert len({s for s in match if s < 128}) == 17
    assert len({s for s in match if s >= 128}) == 47
    for low in range(17):
        add = max(0, 6 - low)
        assert add <= 17 - low and 6 <= low + add <= 17
        assert 20 - add <= 47 - 16
    assert 2 + 2 * 7 + 20 == 36
    max_rank = 84
    assert 128 >= max_rank and 256 >= 2 * max_rank
    assert 45 * 2048 == (29888 - 24128) * 16


def internal(t, c):
    a = 8 * (256 * t - 16768)
    return all(
        max(a, 0) <= (a + 8 * c + j) // 11 * 11 <= min(a + 2048, 8192 * 11) - 11
        for j in range(8)
    )


def ranks():
    assert charge == 5368 and len(affected) == 24
    for t in range(66, 109):
        C = set(range(16, 254)) - affected - {218, 219, 2 * t, 2 * t + 1}
        assert all(internal(t, c) for c in C)
        assert len(C) - 109 >= 101
        if t == 66:
            assert len(C) - 67 >= 144
    assert all(internal(109, c) for c in range(16, 128))
    W = set(range(128, 255)) - {130, 131, 218, 219}
    assert all(internal(65, c) for c in W)
    assert len(W) - 30 - 65 == 28
    assert 112 - 17 - 66 == 29
    large = min(2 * ((101 - 36) * r - charge) - 64 * r for r in range(1024, 2049))
    small = min(2 * ((144 - 36) * r - charge) - 64 * r for r in range(85, 1024))
    ends = min(
        2 * (28 * (r - 84 * (r == 2048)) - charge - 25 * 84) - 32 * (r + 168)
        for r in (1024, 2048)
    )
    print("Rank margins", large, small, ends)
    assert min(large, small, ends) >= 2100
    assert 4096 * 45 * 2048 * 4 * 16 < 2**40


def price():
    hash_error = 16 * F(1, q**6 - 1)
    print("Hash bits", -log2(hash_error))
    assert hash_error * 2**187 < 1
    cost = F(1, 2**190) + F(1, 2**1200) + hash_error
    assert 2 * F("1.01") * cost < F(1, 2**186)


if __name__ == "__main__":
    placement()
    ranks()
    price()
