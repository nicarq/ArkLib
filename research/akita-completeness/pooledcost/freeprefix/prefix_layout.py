from fractions import Fraction as F

Q = 2**32 - 99
FIELD = Q**4


def opportunities():
    for b in range(6, 10):
        labels = set()
        for i in range(1024):
            for j in range(11):
                r, h = divmod(16768 + 11 * i + j, 256)
                k = 3 * h - 64 * b
                if r < 109 and 32 <= k <= 62:
                    assert 64 * b + 32 <= 3 * h < 3 * h + 1 < 64 * b + 64
                    labels.add(i)
        assert len(labels) >= 80
        print("block, labels offering two visible planes", b, len(labels))
    assert (213 * 6 - 1) // 256 == 4 and 213 * 6 + 5 >= 5 * 256
    assert 12288 * 128 + 110 * 512 * 8 - 15 * 1024 * 128 == 28 * 2048
    assert 64 - 28 == 4 * 8 + 4


def paired():
    for j in range(640):
        z = j + 704
        assert 640 <= z < 1408 and z % 11 == j % 11
        for l in range(8):
            s, off = divmod(j * 8 + l, 88)
            t, h = divmod(z * 8 + l, 88)
            assert off == h and s + 64 == t < 128
            a, d = divmod(j * 8 + l, 11)
            b, e = divmod(z * 8 + l, 11)
            assert d == e and a + 512 == b < 1024
    print("matching big addresses and ordinary slices", 640, 640 * 8)


def examples():
    for rank in range(1, 65):
        row = [(i % 64) % rank for i in range(1024)]
        assert row == row[64:] + row[:64]
        assert set(row) == set(range(rank))
        for early in (False, True):
            support = [(1408 + x, 0) if early and x == 0 else (1408 + x,) for x in row]
            assert all(
                1408 <= s[0] < 2560 and len({j // 5 for j in s}) == len(s)
                for s in support
            )
            assert all(s == support[i + 64] for i, s in enumerate(support[:-64]))
            assert all((0 in s) == (early and 1408 in s) for s in support)
            assert len({s[0] for s in support}) == rank == len(set(support))
    print("periodic examples, ranks, early activity cases", 64, 2)


def anchor():
    for i in range(1024):
        start = 16768 + 11 * i
        r = start // 256
        assert 65 <= r <= 109 and 32 <= 2 * r < 2 * r + 1 < 220
        for l in range(8):
            assert 16768 * 2048 + 256 * (88 * i + l) == 2048 * start + 256 * l
            for s in range(16):
                for k in range(8):
                    t = 16 * s + k
                    assert (256 * l + t) // 16 == 16 * l + s and (256 * l + t) % 16 == k
    for r in range(110):
        for i in range(512):
            for l in range(8):
                j = 512 * r + i
                a = 2048 * (j // 256) + 256 * l + j % 256
                assert a // 2048 == 2 * r + i // 256
    print("all first slots, row pairs", 1024, 110)


def bitplanes():
    start = 29 * 1024 * 128
    s = 3 * 256 * 2048 + 110 * 512 * 8 + 110 * 2048 * 8
    assert s - start == 12 * 2048
    s += (512 + 2048 + 4 * 256) * 8
    assert s - start == 26 * 2048
    s += 256 * 8 + 4 * 256 * 32
    assert s - start == 43 * 2048
    for i in range(256):
        for bit in range(32):
            j, h = divmod(s - start + 256 * bit + i, 2048)
            assert j == 43 + bit // 8 and h == 256 * (bit % 8) + i
    s += 256 * 32
    assert s - start == 47 * 2048
    s += 128 * 8 * 2 + 128 * 32 * 2 + 64 * 8 * 2
    assert s == 3908608 and s - start < 53 * 2048
    assert 256 * 32 == 4 * 2048 and 128 * 32 == 2 * 2048
    print("last block, four H planes of eight bits, final cut", s)


def bounds():
    density = F(2**32, Q) ** 256
    assert 2 * 15**2 < Q
    slot = density * sum(F(8) ** (j - 128) for j in range(7))
    assert slot < F(1, 2**360)
    bad_point = F(7 * 9, FIELD)
    assert bad_point < F(1, 2**122)
    squared = F(1, FIELD**3) + F(9 ** (511 * 2), Q**256)
    assert squared < F(1, 2**340)
    print("exponents for slot, point and squared bias", 360, 122, 340)
    silent = 2 * F(1, 4**2048) + F(1, 2**129)
    assert silent < F(1, 2**128)
    ordinary = 20 * Q**64 * F(33**2, Q) ** 1024
    assert ordinary < F(1, 2**19450)
    loss = 240 * ordinary + 4 * silent + F(1, 2**128) + F(1, 2**2050) + slot + bad_point
    assert F(1000421, 10**6) * loss < F(1, 2**60)
    print("aggregate loss exponent", 60)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    opportunities()
    paired()
    examples()
    anchor()
    bitplanes()
    bounds()
