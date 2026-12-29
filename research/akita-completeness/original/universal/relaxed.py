assert __debug__
for j in (*range(48), *range(704, 960)):
    assert all((1024 * r + j) // 48 not in range(129, 141) for r in range(12))
    assert j >= 448 or 96 + j // 32 < 109
    if j >= 704:
        t = (1024 * 20 + j - 15808) // 128
        assert t in (42, 43)
        assert t - 32 == (1024 * 16 + j - 15808) // 128
        assert t - 40 == (1024 * 15 + j - 15808) // 128
assert 4096 * 28 * 2**9700 < 2 ** (512 * (48 - 29))
assert 2 * 4096 * 2 ** (17 * 512 + 3500) < (2**32 - 99) ** 388
