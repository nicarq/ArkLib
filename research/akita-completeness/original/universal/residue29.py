assert __debug__
from fractions import Fraction as Q

q = 2**32 - 99
eta = Q(2**32, q)


def raw(t):
    lo = max(16, 16768 - t * 256)
    hi = min(255, 16768 + 11264 - t * 256)
    return [i for i in range(lo, hi) if i not in range(129, 141)]


def rank():
    seen = 65
    for t in [109, 65, *range(66, 108)]:
        J = [i for i in raw(t) if not (151 <= i < 153 or 184 <= i < 195)]
        if t == 109:
            assert J == list(range(16, 128))
        for s in [1, 2]:
            x = 2 * ((len(J) - seen) * 1024 * s - 2813) - 32768 * s
            assert x > 5000, (t, s, x)
        seen += 1
    assert seen == 109


def late(b, extra):
    return [
        i
        for i in range(16, 255)
        if not 64 * b <= i < 64 * b + 53
        and not 129 <= i < 141
        and (extra or not (151 <= i < 153 or 184 <= i < 195))
        and not 208 <= i < 220
    ]


def check():
    assert 15808 + 128 * 108 == 29696 - 64
    assert (30536 - 29696 + 15) // 16 == 53
    assert 3 * 110 // 4 == 82
    assert 8 * (108 - 82) == 208
    assert 2 * 108 == 216
    for b in range(4):
        assert not set(range(64 * b, 64 * b + 4)).intersection(range(208, 216))
        J = late(b, b == 1)
        top = max(
            sum((8 * (256 * 108 + i - 16768) + p) % 11 == 10 for i in J)
            for p in range(8)
        )
        n = len(J)
        g = 2047 + 511 + 255 + 511 + 4 * 511
        assert g == 5368
        low = min(
            (8 * ((n - 109) * r - g) - 2 * top * r) // 3 - 64 * r
            for r in range(221, 2049)
        )
        print("band", b, "slots", n, "top", top, "surplus", low)
        assert low >= 418
    assert eta**1024 < 2
    assert sum(2 * Q(1, 2 ** (64 * j)) for j in range(1, 257)) < Q(1, 2)
    assert q**8 > 2**255
    assert Q(12, 2**255) + Q(2**24, 2**418) + Q(2**12, 2**5000) < Q(1, 2**248)


if __name__ == "__main__":
    rank()
    check()
