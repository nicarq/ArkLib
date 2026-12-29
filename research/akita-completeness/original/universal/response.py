from fractions import Fraction as Q
from functools import cache

from extraction import level0, q

assert __debug__
D = 2048


def root():
    first = 256 * 6 * 10
    assert first == 15360 and first + 11 * 1024 * 256 // D == 16768
    last = 16768 + 1024 * 11
    assert divmod(last, 256) == (109, 128)
    assert divmod(last * D + 11 * 256, D) == (last + 1, 768)
    assert (last * D + 11 * (256 + D) - 1) // D - 109 * 256 == 140
    assert 8 * 256 * 32 == 32 * D and 256 * 32 <= 32 * D
    assert 2 * D * 1024 * (2**32 - q) < 2**32
    exterior = 1408 - 640
    fee = sum(
        Q(4, 2 ** min(16000, 2 * (exterior * 8 * r - 511) - 32 * 9 * r))
        for r in range(1, 256)
    )
    fee += Q(2, 2 ** min(16000, 2 * (exterior * 8 * 256 - 511) - 32 * 8 * 511))
    assert fee < Q(1, 2**10970)


def positions(r):
    W = [u for u in range(39, 61) if (64 * r + u) % 3 == 0]
    selected = [(64 * r + u) // 3 for u in W]
    assert len(selected) >= 7
    for u in W:
        assert all(not 129 <= (64 * y + u) // 3 <= 140 for y in range(12))
    pairs = []
    for c in selected:
        t = next(y for y in range(96, 109) if (256 * y + c - 16768) % 11 == 0)
        group = 8 * (256 * t + c - 16768) // 11
        assert group < 8192
        assert group * 11 == 8 * (256 * t + c - 16768)
        assert 3 * c - 64 * r >= 39 and 3 * (c + 1) - 64 * r <= 63
        assert all(
            (3 * (c + 1) + s) % 64 not in W or (3 * (c + 1) + s) // 64 == r
            for s in range(3)
        )
        pairs.append((c, t, group))
    assert len({row[2] for row in pairs}) == len(pairs)
    return pairs


@cache
def matching_count(c):
    start = 8 * c % 11
    return len({(start + u) // 11 for u in range(8)}), sum(
        (start + u) % 11 < 10 for u in range(8)
    )


def open14():
    for t in range(66, 96):
        for c in range(256):
            i = 256 * t + c - 16768
            groups, low = matching_count(i % 11)
            assert groups <= 2 and low >= 7
            assert 0 <= 8 * i and 8 * i + 8 <= 1024 * 88
    assert 94 * 32 + 12288 == 14 * 1024 + 960
    assert (14 * 1024 - 12288) // 32 == 64
    assert (15 * 1024 - 12288) // 32 == 96


def price():
    z = Q()
    assert (33**2) < 2**11
    for r in range(12):
        n = len(positions(r))
        rank = 511 + 14 * 64
        z += Q(2 * 10 * 2 * 2**12, 2 ** (3 * n * D - 11 * rank - 64 * 32))
    assert z < Q(1, 2**25430)
    e = Q(4, 2 ** ((112 * 3 - 32) * 30 - 2 * 64 * 11))
    assert e < Q(1, 2**7700)
    assert z + e + Q(1, 2**10970) < Q(1, 2**7700)
    print("Z rows < 2^-25430, E₁,14 < 2^-7700, sum < 2^-7700")


if __name__ == "__main__":
    level0()
    root()
    open14()
    price()
