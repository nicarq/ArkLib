from fractions import Fraction as F

assert __debug__
q = 2**32 - 99
Q = q**4
assert 2 * 32**2 < q and 31**2 < 2**10
assert 11 * 32 == 352
assert 14 * 1024 + 448 == 12288 + 78 * 32
assert 15 * 1024 + 448 == 15808
assert len({(256 * b - 16768) % 11 for b in range(78, 89)}) == 11
assert len({(256 * b - 16768) % 11 for b in range(96, 107)}) == 11
opening = 18 * F(q**10, Q**4) + F(24, Q**2) + F(1, 2**376)
assert opening < F(1, 2**187)
assert opening + F(1, 2**190) < F(1, 2**186)
for r in range(16, 23):
    for j in (0, 64, 192, 320, 448, 576, 704, 832, 960):
        idx = lambda s, k: (s * 1024 + k - 15808) // 128
        a = idx(r, j)
        assert 4 <= a <= 60 and a == idx(r, j + 63)
        assert (1024 * r + j - 15808) % 128 in (0, 64)
        assert all(
            idx(s, k) == a + 8 * (s - r)
            for s in range(15, 23)
            for k in range(j, j + 64)
        )
        assert j + 64 <= 416 or j >= 448
        assert j >= 448 or (15 * 1024 + j + 63 - 12288) // 32 <= 108
        assert {
            s
            for s in range(12)
            for k in range(j, j + 64)
            if (1024 * s + k) // 48 in range(129, 141)
        } <= {6}
        assert (
            len({(1024 * 6 + k) // 48 for k in range(j, j + 64)} & set(range(129, 141)))
            <= 2
        )
assert 511 - 64 == 447 and 1024 - 511 == 513
weak = 6 * 2 * 3 * F(2 ** (18 * 512 + 2048 + 10 * 447), q**513)
repeat = 4096 * 2 * 7 * F(2 ** (22 * 512 + 2 * 2048 * 3), q**1024)
assert weak + F(1, 2**737) < F(1, 2**670)
assert repeat < F(1, 2**9000)
assert opening + F(1, 2**190) + F(1, 2**168) + F(1, 2**223) + F(1, 2**160) + F(
    1, 2**167
) + repeat < F(1, 2**159)
for row in (6, 7, 8, 9):
    high = {6: [0, 1, 2], 7: [6, 7, 8], 8: [14, 15], 9: [17, 18]}[row]
    pairs = {(r, b) for r in high for b in range(4, 10)}
    vertices = {10 * r + b + 414 - 64 * row for r, b in pairs}
    assert min(vertices) >= 0 and max(vertices) < 64 and len(vertices) == len(pairs)
    print(row, sorted(vertices))
