from fractions import Fraction as F

q = 2**32 - 99
assert __debug__
D = 2048
assert F(2**32, q) ** (10 * D) < 2
for i, j in ((2, 88), (3, 32)):
    indices = [110 * i // 4 + k // 8 for k in range(j, j + 80)]
    assert all(66 <= s <= 108 for s in indices)
    assert len({s % 11 for s in indices}) == 10
    assert len({(s % 11, k % 8) for k, s in enumerate(indices)}) == 80 and j % 8 == 0
    assert j + 80 <= 128 or i == 2
    for k in [384 + 16 * (i - 2), *range(432, 688, 16)]:
        rows = {
            (1024 * r + k - 15808) // 128
            for r in range(30)
            if 15808 <= 1024 * r + k < 29888
        }
        Frows = {t for t in rows if t < 65}
        if i == 2:
            Frows.update(range(55, 65))
            assert 109 not in rows
        p = len(Frows) + 11 + 1 + 2 + 1
        assert p <= 34
        if k >= 432:
            assert len([h for h in range(k, k + 16) if (h - 432) % 8 // 2 == i]) == 4
        else:
            assert 352 + 16 * i == k
assert min(4 * 8 * (80 - 34) * r - 32 * r for r in range(1, 256)) >= 1440
assert 4 * (80 * 8 * 128 - 34 * D) - 32 * 256 >= 40960
assert 34 * 2 * (255 * 2 ** (677 - 1440) + 2 ** (677 - 40960)) < 0.5
print("upper 1440; reduced 40960; shared native exception 677")
