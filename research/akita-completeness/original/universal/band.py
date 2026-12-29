from fractions import Fraction as F

from extraction import level0, q

assert __debug__


def span(ts):
    return {
        i // 11
        for t in ts
        for i in range(256 * t - 16768, 256 * (t + 1) - 16768)
        if 0 <= i < 11264
    }


def test():
    level0()
    assert (5**3) < (2 * 4**3)
    assert 2 * (5**3) < 4 * 4**3
    for b in range(24, 29):
        ts = list(range(4 + 8 * (b - 16), 13 + 8 * (b - 16)))
        assert min(ts) >= 66 and max(ts) <= 108
        cells = range(1024 * b, 1024 * (b + 1))
        assert sorted({(i - 15808) // 128 for i in cells}) == ts
        assert all((i - 15808) // 128 in ts[1:-1] for i in cells[64:-64])
        a = len(span(ts))
        d = len(span(ts[1:-1]))
        assert a <= 211 and d <= 164
        print("row", b, "nine, seven raw support", a, d)
    for t in range(66, 109):
        s = 8 * (256 * t - 16768)
        assert s >= 0 and s + 2048 <= 8 * 11264
        groups = range((s + 10) // 11, (s + 2048) // 11)
        assert 2048 - 11 * len(groups) <= 20
        for c in range(256):
            j = s + 8 * c
            assert len({(j + i) // 11 for i in range(8)}) <= 2
            assert sum((j + i) % 11 == 10 for i in range(8)) <= 1

    def bits(p):
        return p * 256 * 68 // 3 - 20 * 256 * 3

    for slots, defect, hashing in [(22, 3, False), (37, 6, False), (45, 5, True)]:
        x = bits(slots) - 32768 * defect
        if hashing:
            x = (x - 65536) // 2
        print(slots, defect, "bits", x)
        assert x >= 500
    assert F(2**32, q) ** (211 * 2048) < 2


if __name__ == "__main__":
    test()
