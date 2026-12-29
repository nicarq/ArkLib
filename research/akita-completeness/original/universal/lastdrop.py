assert __debug__
q = 2**32 - 99


def savings(m, r):
    return 8 * r + max(0, (16 * (1024 * (m - 1) - r) - 512 * m) // 3 - 32768)


def verify():
    assert 2 * 64**2 < q
    I = range(68, 109)
    G = {((256 * t + c) - 16768) // 11 for t in I for c in range(256)}
    assert len(G) == 955
    assert 1024 - len(G) == 69
    assert 67 - (len(I) - 1) == 27
    assert all(
        sum(((256 * t + c - 16768) * 8 + h) % 11 == 10 for h in range(8)) <= 1
        for t in I
        for c in range(256)
    )
    assert 2 * 99 * 955 * 2048 < 2**32
    for b in range(24, 29):
        T = range(4 + 8 * (b - 16), 13 + 8 * (b - 16))
        cells = range(1024 * b, 1024 * (b + 1))
        assert all((j - 15808) // 128 in T for j in cells)
        assert all(
            (15808 + 128 * t + i) // 1024 == b for t in T[1:-1] for i in range(128)
        )
    for m in range(27, 257):
        assert (16 * m * 1024 - 512 * m) // 3 >= savings(m, 0)
        assert 8 * (1024 * m) >= savings(m, 0)
        assert savings(m, 0) >= 104618
    assert all(savings(27, r) >= 104618 for r in range(2**15))
    assert 2 * 41 * 1024 * 256 * 8 < 2**28
    assert 2 * 41 * 1024 * 256 * 8 + 2 * 41 * 4 < 2**28
    assert q**4096 > 2**130000
    assert 104618 - 29 - 102400 > 2100
    print("50 marginal products below 2^-2100")
    for d in range(5):
        print(
            "deficiency",
            d,
            "prefix rank",
            40 + next(m for m in range(27, 257) if savings(m, 0) - 32768 * d >= 104618),
        )


if __name__ == "__main__":
    verify()
