from fractions import Fraction as F

assert __debug__
q = 2**32 - 99
pairs = [
    (2, 3),
    (31, 0),
    (4, 5),
    (9, 8),
    (14, 13),
    (19, 18),
    (24, 25),
    (29, 30),
    (23, 7),
    (28, 12),
    (1, 10),
    (6, 15),
    (11, 17),
    (16, 20),
    (26, 27),
    (21, 22),
]


def layout(pair):
    return [
        (r, b)
        for r in [12, 13, *range(16, 29)]
        for b in range(10)
        if (30 + 10 * r + b) % 64 // 2 in pair
    ]


def price():
    assert sorted(x for pair in pairs for x in pair) == list(range(32))
    assert set(layout((2, 3))) == {(16, i + 6) for i in range(4)} | {
        (23, i) for i in range(4)
    }
    for pair in pairs:
        L = layout(pair)
        assert len({(r >= 16, b) for r, b in L}) == len(L)
        assert len({r for r, b in L if 16 <= r <= 22 and b < 4}) <= 1
        assert len({r for r, b in L if 16 <= r <= 22}) <= 3
    assert 1024 * 23 + 704 == 15808 + 128 * 66
    assert 1024 * 23 + 576 == 15808 + 128 * 65
    assert 64 - 16 - 27 - 11 == 10
    assert 20 - 16 >= 4 and 20 - 4 - 5 - 9 >= 2
    for n, d in [(4, 128), (10, 128), (2, 0)]:
        for s in (1, 2):
            assert 4 * (n * 1024 * s - d) - 2048 * s >= 6000
    assert 6 * 32767 - max(4096 + 8192 * 16, 2048 + 2 * 8192 + 28 * 5824) >= 15000
    for P in (8, 16):
        L = 11 * P
        assert (256 // P) % 11
        assert 16768 % P == 0
        seen = {c % L for c in range(128, 256) if c % 64 < 36}
        assert len(seen) == (60 if P == 8 else 72)
        assert len(seen) - P - (P + 5 + 5) >= 4
        assert next(i for i in range(1, 11) if pow(q, 1024 * i, 11) == 1) == 5
        assert 28 - P - 5 - 5 >= 2
        assert 1 + q**1024 + q**2048 + q**3072 < q**4096
    assert min(4 * (2 * 1024 * s - 384) - 2048 * s for s in (1, 2)) >= 4608
    assert 2 * 30**2 < q
    error = (
        F(1, 2**677)
        + 4 * 2 * 4 * F(5 * 8**9, q) ** 256
        + 2**18 * F(1, 2**4608)
        + 16 * F(1, 2**18000)
    )
    assert error < F(1, 2**676)
    print("periodic 150, 16 groups, price below 2^-676")


if __name__ == "__main__":
    price()
