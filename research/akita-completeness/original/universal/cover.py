from fractions import Fraction as F

from suffix import checkwindows, layout, window

assert __debug__


def cover():
    covers = []
    for gap in range(16):
        for h in range(2):
            J = {
                j
                for j in range(512)
                if not (224 <= j < 352 and (j - 224) % 16 == gap)
                and not (384 <= j < 416 and j % 2 == h)
            }
            assert len(J) == 488
            covers.append(J)
    for j in range(512):
        count = sum(j in J for J in covers)
        assert count == (30 if 224 <= j < 352 else 16 if 384 <= j < 416 else 32)
    print("32 windows with 488 pairs each")


def anchor():
    n = len(window(66))
    assert n == 208
    assert 2 * (26 * 1024 - 2044) - 32 * 1024 > 16000
    for i in range(2048):
        assert (
            sum((8 * (256 * 66 - 16768 + c) + i // 256) % 11 == 10 for c in window(66))
            <= 21
        )
    assert 127 >= 3 * 31
    net = F()
    for r in range(1, 2049):
        if r <= 31:
            e = (r + 1) // 2
            rank = n * e - (109 * 256 + 2044) // (256 // e)
            bits = max(2 * rank, (8 * rank - 2 * r * 21) // 3) - 32 * (r - 1)
            net += F(2 * (r + 1), 2 ** min(1000, bits))
        else:
            bits = 2 * ((n - 109) * r - 2044) - 32 * (2 * r - 1)
            net += F(4, 2 ** min(1000, bits))
        assert bits >= 185
    assert 2 * 4096 * 16 * net < F(1, 2**165)
    print("anchor <2^-165")


def late():
    d = 2044 + 4095
    net = F()
    for r in range(1, 257):
        if r <= 35:
            rank = 8 * 136 * r - (110 * 2048 + d) // (256 // r)
            count = 2 * r
        else:
            rank = 8 * 26 * r - d
            count = 4 * r
        bits = 4 * rank - 32 * count
        assert bits >= 540
        net += F(16, 2 ** min(1000, bits))
    assert 32 * 2 * net < F(1, 2**510)
    print("late <2^-510")


if __name__ == "__main__":
    layout()
    checkwindows()
    cover()
    anchor()
    late()
