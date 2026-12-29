from fractions import Fraction as Q

from together import bands, q, tile

assert __debug__


def p(e):
    return Q(1, 1 << e)


def check():
    assert (2**32 - 99) == q and q**1024 > 2**32767
    assert Q(2**32, q) ** (128 * 300) < Q(1001, 1000)
    assert 256 * 8 == 16 * 128 == 2048
    assert q**16384 > 2 ** (32 * 16384 - 1)
    for r in range(15, 29):
        A = [1024 * r + j - 15808 for j in range(1024) if 15808 <= 1024 * r + j < 29888]
        assert len(A) == (576 if r == 15 else 1024)
        assert min(A) % 16 == 0 and len(A) % 16 == 0
    assert 14 * 10 == 140 and 140 * 3 * p(190) < p(181)
    for r in [2, 11]:
        assert all(r in bands(6, b) for b in (2, 3))
        seen = [(64 * r + i) // 3 for i in range(64)]
        assert set(seen) == set(range(42 + 192 * (r == 11), 64 + 192 * (r == 11)))
    assert (tile(2, 2), tile(11, 2)) == (52, 14)
    assert all(tile(2, b) // 8 != tile(11, b) // 8 for b in (2, 3))
    assert (16768 % 256, (16768 + 11) % 256) == (128, 139)
    assert (
        256 * 11
        + 2048 * 22
        + 256 * 11
        + 2048 * 32
        + 256 * 32
        + 128 * 22
        + 128 * 64
        + 64 * 22
    ) < 67 * 2048
    assert [6 * i for i in (8, 40)] == [48, 240]
    assert all(pow(128, i % 5) < q // 2 for i in (8, 40))
    for m in [0, 1, 2, 4, 8, 16, 24]:
        d = 1024 * m
        loss = 128 * 3
        b = max((2048 * s + 191 + 8 // s * (d * s + loss) + 31) // 32 for s in [1, 2])
        assert 32 * b >= max(2048 * s + 191 + 8 // s * (d * s + loss) for s in (1, 2))
        print("free directions charge", m, "threshold", b)


if __name__ == "__main__":
    check()
