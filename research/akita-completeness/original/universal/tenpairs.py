from fewer import A, H, O, p

assert __debug__
layout = (
    (0, 31),
    (4, 5, 8),
    (13, 24, 25),
    (18, 29, 30),
    (2, 3, 11),
    (16, 22, 23),
    (21, 27, 28),
    (1, 7, 9, 10),
    (6, 12, 14, 15),
    (17, 19, 20, 26),
)


def cost(n, h, s):
    return 8192 * n + 2048 * s + 128 * h * (8 // s)


def check():
    assert sorted(t for ts in layout for t in ts) == list(range(32))
    for ts in layout:
        for i in range(5):
            h = H(ts, i)
            y = sorted(h & A)
            assert len(y) <= 1 or (len(y) == 2 and y[0] <= 22 and 24 <= y[1] <= 26)
            assert len(h & O) <= 1
        l = (H(ts, 0) | H(ts, 1)) & A
        if len(l) == 1:
            continue
        e, r = sorted(l)
        assert e in range(17, 23) and r in range(24, 27)
        assert all(e in H(ts, i) for i in [0, 1])
        (b,) = [i for i in [0, 1] if r in H(ts, i)]
        h = 3 + sum(2 * len(H(ts, i) & O) for i in [0, 1])
        if e == 17:
            h += 1
        else:
            assert (4 + 8 * (e - 16)) * 256 >= 6 * 640
        assert h <= 5 and b == int(e in {17, 21, 22})
        print(e, r, "late pair", b, "cost", h)
    for s in [1, 2]:
        for r in range(1, 10):
            assert 32767 * r - cost(2 + r, 5, s) >= 1023
        for e in range(4, 10):
            assert 32767 * (e - 2) - cost(1 + e, 2, s) >= 1023
    assert 130 * 3 * p(1023) + p(3900) < p(1014)


if __name__ == "__main__":
    check()
