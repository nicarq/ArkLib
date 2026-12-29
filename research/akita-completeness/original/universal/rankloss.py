from math import comb

assert __debug__
q = 2**32 - 99
N = 2048 * 256
assert 2 * 99 * ((9 * N + 10) // 11 + 512) < 2**32
assert (3 * 9 * 31 * 21) < 8 * 47**2
assert 3 * 128 < 8 * 7**2
assert 12**2048 * 2**232 < 13**2048
assert (109 * 109 * 2 * 22 * 272) ** 10 < 2**158 * (4 * 7 * 100) ** 10
for n in (8, 9):
    for s in range(3, n + 1):
        u = n - s
        digits = s * (256 - u) * 2048
        piv = 3 * digits - 256 * s * 187 - 256 * s * (2 * u + 2)
        support = (79 * N + 9) // 10 + n * 512 * 32
        assert (4 * comb(n, u) * comb(256, u)).bit_length() + support + (
            s - 2
        ) * 65536 + 20000 < piv
    limit = 454 if n == 8 else 518
    outbits = (n - 2) * 65536
    leakage = (1024 * (n - 7) + 2047 + 511 + 128 + 4 * 128) * 32 + limit * 512
    print(n, limit, outbits - leakage - 6 * 4096)
    assert outbits - leakage - 6 * 4096 >= 620
    row = n + 19
    anchors = range(93, 101) if n == 8 else range(100, 109)
    assert len(anchors) == n
    assert min((256 * a - 16768) // 11 for a in anchors) >= 640
    assert max((256 * a + 255 - 16768) // 11 for a in anchors) < 1024
    assert len({(8 * 256 * a) % 11 for a in anchors}) == n
    assert all(82 <= a < 110 for a in anchors)
    cells = {15808 + 128 * a + i for a in anchors for i in range(128)}
    assert len(cells - set(range(row * 1024, (row + 1) * 1024))) == 64 * (n - 7)
    assert cells & set(range(row * 1024, (row + 1) * 1024)) == set(
        range(row * 1024 + (64 if n == 8 else 0), (row + 1) * 1024)
    )
