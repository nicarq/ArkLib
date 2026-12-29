from fractions import Fraction as F
from itertools import combinations

assert __debug__
q = 2**32 - 99


def tile(r, b):
    return (30 + 10 * r + b) % 64


def rows(r):
    return set(range(4 + 8 * (r - 16), 13 + 8 * (r - 16)))


def G(r):
    return {
        j // 11
        for t in rows(r)
        if t >= 65
        for j in range(256 * t - 16768, 256 * (t + 1) - 16768)
        if j >= 0
    }


def price(m, n, d, charge):
    margin = (16 * ((m - 1) * 1024 - d) - 512 * m) // 3 - 32768 - 4096 * n - charge
    assert margin >= 4000, (m, n, d, margin)


def partners(r, B):
    tiles = {tile(r, b) for b in B}
    E = [
        (s, b)
        for s in [12, 13, *range(16, 23)]
        for b in range(10)
        if tile(s, b) in tiles
    ]
    assert len({(s >= 16, b) for s, b in E}) == len(E)
    assert len({s for s, b in E if s >= 16 and b < 4}) <= 1
    F = set().union(*(rows(s) for s, b in E if s >= 16))
    low = {b for s, b in E if s >= 16 and b < 4}
    d = 128 * sum(s < 16 for s, b in E)
    return len(F), low, d


def verify():
    assert len({tile(r, b) for r in range(23, 29) for b in range(10)}) == 60
    assert set(range(64)) - {
        tile(r, b) for r in range(23, 29) for b in range(10)
    } == set(range(4))
    assert {
        (s, b) for s in [12, 13, *range(16, 23)] for b in range(10) if tile(s, b) < 4
    } == {(16, b) for b in range(2, 6)} | {(22, b) for b in range(6, 10)}
    for r in range(23, 29):
        g = len(G(r))
        assert g <= (82 if r == 23 else 211)
        B = {0, 1, 2, 3} | ({8, 9} if r < 28 else set())
        f, low, d = partners(r, B)
        assert not low
        price(
            256 - g - f - 8,
            len(B),
            d + (128 * len(B) if r == 23 else 0),
            6 * 65536 if r == 23 else 0,
        )
        for S in combinations(range(4, 8), 2):
            f, low, d = partners(r, S)
            assert low == {j - 4 for j in S} and f == 9
            price(128 - g + (0 if r == 23 else 110) - f - 8, 2, d, 0)
        if r == 23:
            continue
        for i in range(1, 4):
            for S in combinations(range(4, 8), i):
                f, low, d = partners(r, S)
                assert f == 9 and d <= 128 * i
                assert 8 * (512 * 5 - d) - 4096 * i >= 4000
        for b in range(4, 10 if r == 28 else 8):
            f, low, d = partners(r, [b])
            assert len(low) == 1 and f <= 18
            assert all(tile(s, b) != tile(r, b) for s in [12, 13, *range(16, 23)])
            price(256 - g - f - 1 - 8, 1, d, 0)
    assert 64 - 109 // 2 == 10
    assert 8 * 1024 - 4096 >= 4000
    assert (16 * 37 * 1024 - 512 * 37) // 3 - 32768 >= 100000
    assert 2 * 99 * 211 * 2048 < 2**32
    assert q**384 > 2**12000
    assert 1 + 6 * 3 + 2 == 21
    assert 2 * 9 * (256 * 1024 * 8 + 8) < 2**28
    assert 21 * (F(1, 2**3971) + F(1, 2**12000) + F(1, 2**18000)) < F(1, 2**3960)
    print("150 products in 21 groups, charge below 2^-3960")


if __name__ == "__main__":
    verify()
