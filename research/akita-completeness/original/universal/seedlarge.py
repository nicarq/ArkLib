from fractions import Fraction as F

from suffix import window

assert __debug__
D = 2048
p = 6 * 512 * 128
a = 4 * 511 + 255 + 34 * 128
b = a + 511 + 4095
assert (a, b) == (6651, 11257)


def W():
    m = 15692
    assert (141 * 1024 - 113000) // 2 >= m
    assert (141 * 512 - (113000 - 78000)) // 2 >= m
    assert m - (a + 511 + 2047) == 6483
    for t in range(66, 109):
        c = window(t) | set(range(16, 32))
        assert len(c) >= 222
        assert not c.intersection(range(129, 141))
        x = (256 * t - 16768) * 8
        assert all(
            x <= (x + 8 * i) // 11 * 11 and ((x + 8 * i + 7) // 11 + 1) * 11 <= x + 2048
            for i in c
        )
    one = 2 * (113 * 1024 - 78000 - m) - 32768
    two = 2 * (113 * 2048 - 113000 - m) - 65536
    assert min(one, two) >= 11000
    assert 2 * 2 * 43 * 3 * 4 < 2**100


def layout():
    S = set(range(104, 128))
    c = set(range(16, 224))
    hit = set()
    for k in range(1024):
        for mode in range(2):
            row = (
                (24 if k < 320 else 27 if k < 704 else 25 if k < 960 else 23)
                if mode
                else (25 if 704 <= k < 960 else 26)
            )
            raw = row * 1024 + k - 15808
            assert 66 * 128 <= raw < 109 * 128
            start = 55 if raw < 82 * 128 else 82
            j = raw - 128 * start
            if mode:
                assert j // 16 in S or j // 16 < 16
            else:
                assert start == 82
                if j // 16 >= 16:
                    hit.add(j // 16)
    assert hit <= c and len(c - hit) == 160 and 8 * len(hit) == 384
    assert 113000 - D * len(S) == 63848
    assert 82 * 128 + 224 * 16 == 110 * 128
    for i in range(6):
        loss = 0
        for j in range(32):
            start = 512 * i + 16 * j
            g = (start + 15) % 3
            loss += g
            for n in range(17):
                assert (
                    3 * sum(k % 3 == 0 for k in range(start + 16 - n, start + 16))
                    >= n - g
                )
        assert loss <= 33


def slack(d, u=0):
    H = min(12, (d + 2048 * (65 + 16 + u)) // (512 * 64))
    return 2112 * H


def defect():
    worst = 10**6
    for r in range(1, 257):
        loss = (a + 4095) * r // 128 if r < 64 else a + 2047
        margin = 4 * (8 * 26 * r - loss) - 128 * r
        assert margin >= 368
        if r >= 28:
            worst = min(worst, margin)
    assert worst >= 10264
    assert 256 * 16 * 4 <= 2**14
    print("defect price", worst)


def prices():
    W()
    layout()
    defect()
    best = min(
        (min(d, 87024) - 4096 - slack(d, 24) - 3 * (a + 1022 + 2047), d)
        for d in range(63848, p + 1)
    )
    print("deletion", best)
    assert best[0] >= 11200
    best = (10**8,)
    lo = 10**8
    for d in range(65536, 113001):
        B = d - 4096 - slack(d) - 3 * (a + 511 + 2047)
        lo = min(lo, B)
        for r in range(1, 64):
            loss = ((d + 2 * b) * r) // 256
            full = 4 * (8 * (208 - 110) * r - loss)
            partial = 4 * max(0, 8 * (160 - 110) * r - loss) + max(0, B - 3 * 384 * r)
            best = min(best, (max(full, partial) - 64 * r, d, r))
    print("low, small-r worst", lo, best)
    assert min(lo, best[0]) >= 11200
    for r in range(64, 257):
        z = min(128, r)
        R = 8 * (208 - 110) * z - ((113000 + 2 * b) * z) // 256
        assert 4 * R - 64 * r >= 11200
        if r < 128:
            assert 4 * 6483 - 64 * r >= 11200
    assert 32 * 54 == 1728
    assert 16 * (
        F(1, 2**9300)
        + F(1, 2**10000)
        + F(1, 2**13000)
        + F(1, 2**10250)
        + F(8 * 256 + 2, 2 ** (11200 - 1728))
    ) < F(1, 2**9050)


if __name__ == "__main__":
    prices()
