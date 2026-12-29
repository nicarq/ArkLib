from fractions import Fraction as F

from retain import slots
from shape import geometry
from suffix import window
from together import colors, tile

assert __debug__


def test():
    for b in range(4):
        for r in [*range(12), 14, 15, *range(23, 30)]:
            W, C, _ = geometry(r, b)
            k = colors[tile(r, b)]
            h = [slots(k, a) for a in range(4)]
            if r in (14, 15):
                assert (
                    4 * (len(W) * 8 * 52 - 1022 - 510 - 3 * 128 - 1536)
                    - 32 * (511 + 128)
                    > 2000
                )
                continue
            assert 2 * ((len(C) - 65 - 42) * 1024 - 36 * 128) - 32768 > 5000
            if r < 12:
                prior = sum(len(v & (set(range(12)) | {14, 15})) for v in h) - 1
                for s in (1, 2):
                    assert (
                        7200 * len(W)
                        - (8 // s) * (5112 + 4096 + 1536 + 128 * prior)
                        - 2048 * s
                        >= 1500
                    )
            else:
                prior = (
                    sum(len(v - (set(range(12, 14)) | set(range(16, 23)))) for v in h)
                    - 1
                )
                for s in (1, 2):
                    assert (
                        4 * (len(W) * 1024 * s - 1536 - 5112 - 128 * prior) - 2048 * s
                        >= 500
                    )
                assert (
                    min(len(C & set(h)) for h in (range(130, 254), range(4, 126))) >= 90
                )
                assert 2 * ((90 - 66) * 1024 - 36 * 128) - 32768 > 7000


def budget():
    d = 36 * 128 + 4 * 128 + 1533 + 510
    assert d == 7163
    for t in range(65, 110):
        C = window(t) - {64 * a + 2 * (t % 32) + i for a in range(4) for i in (0, 1)}
        assert len(C) - (65 if t == 65 else 66 if t == 109 else 109) >= 24
    for t in (66, 96):
        C = set(range(4, 254)) - {218, 219, 2 * t, 2 * t + 1}
        assert len(C) == 246
        assert (
            max(
                sum((8 * (256 * t - 16768 + c) + j) % 11 == 10 for c in C)
                for j in range(8)
            )
            <= 23
        )
    p = lambda n: F(1, 2 ** min(n, 1000))
    cost = F()
    for r in range(1, 2049):
        loss = d * r // 128 if r < 64 else (1533 * r // 256 + 5630 if r < 128 else d)
        rank = 137 * r - loss
        bits = max(2 * rank, (8 * rank - 46 * r) // 3) - 32 * (2 * r - 1)
        assert bits >= 171
        cost += 4 * p(bits)
    assert 2 * 4096 * 7 * cost < p(153)
    for r in range(1, 257):
        loss = (
            (d + 4095) * r // 128
            if r < 64
            else ((1533 + 4095) * r // 256 + 5630 if r < 128 else d + 4095)
        )
        assert 4 * (8 * 26 * r - loss) - 128 * r >= 350
        assert 4 * (8 * 21 * r - (5630 * r // 128 if r < 64 else 5630)) - 64 * r >= 400
    assert p(153) + p(173) + 20 * p(178) + p(182) + 2**40 * p(350) < p(152)
    print("all-E retained price < 2^-152")


if __name__ == "__main__":
    test()
    budget()
