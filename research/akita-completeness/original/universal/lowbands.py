from fractions import Fraction as F

from together import bands, q, union

assert __debug__


def p(n):
    return F(1, 1 << n)


def verify():
    assert q**1024 > 2**32767
    assert (31**256) * (61**768) < 2**5824
    for k in range(7):
        for b in range(10):
            H = bands(k, b)
            assert len(H & set(range(24, 29))) <= 1 and len(H & {12, 13, 14}) <= 2
        L = union(bands(k, b) for b in range(4)) & set(range(24, 29))
        assert len(L) <= 2 and (28 not in L or L == {28})
    for b in range(24, 29):
        t = 4 + 8 * (b - 16)
        a = 256 * t - 16768
        for g in range(a // 11, (a + 9 * 256 - 1) // 11 + 1):
            parts = [
                len(
                    set(range(11 * g, 11 * g + 11))
                    & set(range(a + 256 * j, a + 256 * (j + 1)))
                )
                for j in range(9)
            ]
            if max(parts) < 2:
                assert b == 28 and g == 802 and parts == [1] + [0] * 8
    assert 8**2048 < q**768 * p(4000)
    for r in (1, 2, 3, 4):
        o = 2 if r < 4 else 0
        for z in range(1, 10):
            n = r + 2 * z
            bits = (
                32767 * (z + int(r > 1))
                - 1024 * o
                - max(128 * 32 + 8192 * n, 64 * 32 + 8192 * 2 + 5824 * (2 * n - 4))
            )
            assert bits >= 510
    assert 150 * p(510) + 10 * p(3000) + p(4000) < p(502)
    print(
        "seven groups verified; rank one unrestricted; ranks 2-4 with middle activity"
    )


if __name__ == "__main__":
    verify()
