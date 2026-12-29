from itertools import combinations

from pairgroups import p, q, tile

assert __debug__
small = (
    (0, 31),
    (3, 4),
    (5, 24),
    (8, 29),
    (1, 9, 25),
    (14, 16, 30),
    (2, 11, 13),
    (7, 18, 21),
    (12, 23),
    (17, 28),
    (6, 10, 19),
    (15, 22, 26),
    (20, 27),
)
large = (
    (1, 17),
    (15, 31),
    (0, 16),
    (2, 18),
    (3, 14),
    (4, 25),
    (5, 21),
    (6, 22),
    (19, 30),
    (8, 24),
    (9, 10),
    (20, 26, 27),
    (7, 23),
    (28, 29),
    (11, 12, 13),
)
A = set(range(16, 29))
O = {12, 13}
B = {0, 1, 2, 3, 4, 5, 10, 11, 14}


def H(ts, i):
    return {r for r in range(30) if tile(r, 2 * i) // 2 in ts}


def check():
    for layout, F in [(small, O), (large, O | B)]:
        assert sorted(t for ts in layout for t in ts) == list(range(32))
        for ts in layout:
            assert len((H(ts, 0) | H(ts, 1)) & A) <= 2
            for i in range(5):
                h = H(ts, i)
                y = sorted(h & A)
                assert len(y) <= 1 or (
                    i >= 2 and len(y) == 2 and y[0] <= 22 and 24 <= y[1] <= 26
                )
                assert len(h & F) <= 1
                if F != O:
                    if h & {22, 23}:
                        assert not h & F
                    if 16 in h:
                        assert not (h & F) - {0}
                    if 28 in h and h & B:
                        assert i == 0 and h & B == {1}
        for i, j in combinations(range(5), 2):
            if layout == large:
                assert sum(bool(H(ts, i) & F and H(ts, j) & F) for ts in layout) <= 9
        print(
            len(layout),
            "groups, simultaneous pairs",
            [
                (ts, i, sorted(H(ts, i) & A))
                for ts in layout
                for i in range(5)
                if len(H(ts, i) & A) == 2
            ],
        )
    for r in (24, 25, 26):
        a = (4 + 8 * (r - 16)) * 256 - 16768
        b = a + 9 * 256
        assert any((a + 256 * j) % 11 == 0 for j in range(10))
        assert min((11 - a % 11), b % 11 or 11) >= 5
        assert 256 % 11 == 3
    assert 32767 - 2048 - 4096 - 2 * 8192 > 1534
    assert (13 + 16 * 2) * 2 * 2 * p(4096) + p(4000) + 130 * 3 * p(1534) < p(1524)
    assert (1 << 32) ** (128 * 300) * 1000000002 * 1000 < q ** (
        128 * 300
    ) * 1000000000 * 1001


if __name__ == "__main__":
    check()
