assert __debug__


def main():
    rows = [0, 1, 2, 3, 4, 5, 7, 9, 10, 11]
    for r in rows:
        W = [j for j in range(12, 61) if (64 * r + j) % 3 == 0]
        C = [(64 * r + j) // 3 for j in W]
        assert len(W) >= 16 and min(C) >= 4 and max(C) <= 254
        for j in W:
            for t in rows:
                c = (64 * t + j) // 3
                assert c < 128 or 153 <= c < 184 or c >= 195
                assert t == r or all(abs(c - v) > 1 for v in C)
    for delta in range(3):
        d = 8 - 4 * delta
        for s in (1, 2):
            a = (
                7200 * 16
                - (8 // s) * (1024 * d * s + 766 + 128 * 10)
                - 2048 * s
                - 32768 * delta
            )
            b = 2 * (128 - d - 5) * 1024 * s - 32768 * s - 32768 * delta
            c = 2 * (256 - d - 5 - 43) * 1024 * s - 32768 * s - 32768 * delta
            f = 4 * (1024 * s * (64 - d - 49) - 5 * 128) - 2048 * s
            print(delta, s, a, b, c, f)
            assert min(a, b, c, f) > 4000
    assert 15808 + 128 * 69 == 24 * 1024 + 64
    assert (15808 + 128 * 108) - 28 * 1024 == 960
    assert 7 + 3 + 1 + 1 + 1 == 13
    from fractions import Fraction as Q

    assert Q(2**32, 2**32 - 99) ** (128 * 110) * Q(1000000002, 10**9) < Q(1001, 1000)


if __name__ == "__main__":
    main()
