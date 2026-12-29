from fractions import Fraction as F

assert __debug__
q = 2**32 - 99


def G(I):
    return {
        i // 11
        for t in I
        for i in range(256 * t - 16768, 256 * (t + 1) - 16768)
        if i >= 0
    }


def tset(R):
    return {
        (j - 15808) // 128
        for r in R
        for j in range(1024 * r, 1024 * (r + 1))
        if (j - 15808) // 128 >= 65
    }


def savings(m):
    return (16 * ((m - 1) * 1024 - 12800) - 512 * m) // 3 - 32768


def verify():
    assert (15808 + 128 * 65) - 1024 * 23 == 576
    assert (15808 + 128 * 66) - 1024 * 23 == 704
    assert 16768 - 256 * 65 == 128
    assert 109 * 256 <= 16768 + 11 * 1024
    assert tset(range(23, 29)) == set(range(65, 109))
    assert G(range(65, 109)) == set(range(1013))
    assert 2 * 99 * 1013 * 2048 < 2**32
    assert 2 * 64**2 < q and q**384 > 2**12000
    assert 256 - 65 - 128 == 63
    assert 256 - 65 - 43 >= 63
    tile = lambda r, b: (30 + 10 * r + b) % 64
    groups = {
        tile(r, b): (r - 16 + b // 4) % 7 for r in range(16, 23) for b in range(10)
    }
    for r in range(23, 29):
        assert any(
            (15808 + 128 * t) // 1024 == (15808 + 128 * t + 127) // 1024 == r
            for t in range(66, 109)
        )
    for k in range(7):
        late = [
            (r, b) for r in range(23, 29) for b in range(10) if groups[tile(r, b)] == k
        ]
        I = tset({r for r, b in late})
        assert len(late) <= 10 and len(I) <= 17 and len(G(I)) <= 397
        print(k, len(late), len(I), len(G(I)))
    assert 2 * 44 * (256 * 1024 * 8 + 8) < 2**28
    assert 8 * 256 * 1024 > 200000
    assert savings(63) == 226816
    for n in (10, 60):
        m = next(m for m in range(1, 257) if savings(m) - 65536 >= 4096 * n + 2000)
        print("targets", n, "minimum m with zero deficiency", m)
    assert savings(148) - 65536 >= 4096 * 60 + 2000
    assert 7 * (F(1, 2**1971) + F(6, 2**12000)) + F(1, 2**18000) < F(1, 2**1960)


if __name__ == "__main__":
    verify()
