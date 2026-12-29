from fractions import Fraction as F

from together import q, tile

assert __debug__


def p(n):
    return F(1, 1 << n)


def group(r, b):
    return tile(r, b) % 32 // 2


def check():
    assert q**1024 > 2**32767 and (31**256) * (61**768) < 2**5824
    assert F(2**32, q) ** (128 * 300) < F(1001, 1000)
    for r in range(16, 29):
        a = 4 + 8 * (r - 16)
        assert 1024 * r - 15808 == 128 * a + 64
        assert a + 8 <= 108
        for g in range(1024):
            offsets = [
                j
                for j in range(16768 + 11 * g, 16779 + 11 * g)
                if a <= j // 256 <= a + 8
            ]
            if (
                offsets
                and max(sum(x // 256 == j for x in offsets) for j in range(a, a + 9))
                == 1
            ):
                assert (r, g, offsets) == (28, 802, [25600])
        if 17 <= r <= 21:
            assert a >= 6 and a + 8 < 60
    for r in [0, 1, 2, 3, 4, 5, 10, 11]:
        for c in range(64):
            assert not 128 <= (64 * r + c) // 3 < 195
    assert (
        256 * 11
        + 2048 * 22
        + 256 * 11
        + 2048 * 32
        + 256 * 32
        + 128 * 22
        + 128 * 64
        + 64 * 22
        < 67 * 2048
    )
    assert 6 * 256 == 256 * 6
    assert 64 * 256 <= 16768 and 96 * 256 < 109 * 256
    A = {0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 14}
    for i in range(5):
        for j in range(i + 1, 5):
            assert len({group(r, 2 * i) for r in A} & {group(r, 2 * j) for r in A}) <= 8
    for k in range(16):
        A = [{r for r in range(30) if group(r, b) == k} for b in range(10)]
        for H in A:
            assert len(H & set(range(16, 29))) <= 1
            assert len(H & set(range(15))) <= 1
            if len(H) == 2:
                assert max(H) - min(H) == 16
            if 28 in H:
                assert 12 in H
        L = set.union(*A[:4]) & set(range(16, 29))
        assert len(L) <= 2
        if 28 in L:
            assert L <= {25, 28}
        print(k, sorted(L), [sorted(h) for h in A[::2]])
    for z in range(1, 10):
        n = 1 + 2 * z
        bits = (
            32767 * z
            - 1024
            - max(128 * 32 + 8192 * n, 64 * 32 + 8192 * 2 + 5824 * (2 * n - 4))
        )
        assert bits >= 1534
    assert 32767 - 1024 - 8192 - 2048 * 2 > 10000
    assert 2 * 8**2048 * q**64 < q**768 * p(4000)
    assert 13 * 2 * 2 * p(4096) + p(4000) + 130 * 3 * p(1534) < p(1524)
    assert 240 == 15 * 10 + 9 * 10


if __name__ == "__main__":
    check()
