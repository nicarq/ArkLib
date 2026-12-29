assert __debug__
S = 2**10
assert (33**1000) * 2**2955 <= 256**1000
for i in range(66, 109):
    C = set(range(16, 254))
    x = (i * 256 - 16768) * 8
    assert all(
        (x + 8 * c) // 11 * 11 >= x and ((x + 8 * c + 7) // 11 + 1) * 11 <= x + 2048
        for c in C
    )
    assert all(
        min((x + 8 * c + j) % 11, (x + 8 * c + j + 4) % 11) <= 8
        for c in C
        for j in range(4)
    )
    assert len(C) - 107 == 131


def cost(M, P, u=0):
    single = ((131 - u) * S - M) * 2955 // 1000 - 32 * S
    both = 2 * ((131 - u) * 2 * S - P) - 64 * S
    print(M, P, u, single, both)
    assert single >= 9340 and both >= 9340
    assert 2 * 43 * 3 < 2 ** (min(single, both) - 9300)


cost(119824, 230848)
cost(87024, 165048, 32)
cost(95248, 181696, 24)
for start in (104, 168):
    ks = []
    for b, u, v in ((55, start, start + 24), (82, start, start + 24), (82, 0, 16)):
        for j in range(16 * u, 16 * v):
            y = 128 * b + j
            row, k = divmod(15808 + y, 1024)
            assert 66 <= y // 128 < 109
            assert 23 <= row <= 28
            ks.append(k)
    assert sorted(ks) == list(range(1024))
for total, before in ((113000, 63848), (110852, 61700)):
    assert total - 24 * 2048 == before
    assert before <= 95248
