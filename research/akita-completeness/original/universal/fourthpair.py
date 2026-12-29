from fractions import Fraction as F
from math import comb

assert __debug__
q = 2**32 - 99
M = 2**129


def geometry():
    for r in (1, 2, 4, 5, 10, 11):
        sl = range(64 * r, 64 * (r + 1))
        c = range(sl.start // 3, (sl.stop - 1) // 3 + 1)
        l = c[1:]
        f = {x for x in c if 3 * x in sl and 3 * x + 2 in sl}
        assert len(c) == 22 and len(l) == 21 and l[0] in f
        assert all(x // 3 == c[0] or x // 3 in l for x in sl)
        assert c[-1] < 128 or c[0] >= 128
        n = 0
        for row in range(66, 110) if c.start < 128 else range(65, 109):
            off = 256 * row - 16768
            assert 0 <= off + c[0] and off + c[-1] < 11264
            seen = sorted({(off + x) // 11 for x in l})
            assert len(seen) <= 3
            n += int((off + c[0]) // 11 not in seen)
            if len(seen) == 3:
                j = seen[1]
                assert set(range(11 * j - off, 11 * j + 11 - off)) <= f
        assert n == 4


def prices():
    assert 2**98 < comb(127, 31)
    assert q > 2 * 32**2
    K = 1 + 32 * 64 + 4 * 2048
    assert 2 ** (2 * 129 + 2 * K + 42000) < q**2048
    assert (2**128 + q) < M
    assert (2 + F(2**128 + q, M)) * 3 < 12
    print(
        "K",
        K,
        "exception bits >",
        42000,
        "comparison before first pass",
        float((2 + F(2**128 + q, M)) * 3),
    )


if __name__ == "__main__":
    geometry()
    prices()
