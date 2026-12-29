from fractions import Fraction as F

from extraction import level0, q
from suffix import checkwindows, layout, window

assert __debug__


def orders():
    for n, r in ((512, 128), (4096, 1024)):
        assert pow(q, r, n) == 1 and pow(q, r // 2, n) != 1
    assert 55 + 80 // 8 == 65 and 82 + 215 // 8 == 108
    assert 55 + 215 // 8 < 82
    assert 8 * 256 == 2048 and 8 * 256 * 8 == 64 * 256


def ranks():
    d = 4 * 511
    n = len(window(66))
    assert n == 208
    assert 2 * (26 * 1024 - d) - 32 * 1024 > 16000
    for i in range(2048):
        assert (
            sum((8 * (256 * 66 - 16768 + c) + i // 256) % 11 == 10 for c in window(66))
            <= 21
        )
    anchor = F()
    for r in range(1, 2049):
        base = (n - 109) * r
        rank = base - (d * r // 256 if r < 128 else d)
        bits = max(2 * rank, (8 * rank - 2 * r * 21) // 3) - 32 * (2 * r - 1)
        assert bits >= 199
        anchor += F(4, 2 ** min(1000, bits))
    assert 2 * 4096 * anchor < F(1, 2**183)
    print("anchor < 2^-183")
    d += 4095
    late = F()
    for r in range(1, 257):
        base = 8 * (136 - 110) * r
        rank = base - (d * r // 256 if r < 128 else d)
        bits = 4 * rank - 32 * 4 * r
        assert bits >= 612
        late += F(16, 2 ** min(1000, bits))
    assert 2 * late < F(1, 2**606)
    print("late < 2^-606")
    assert (F(2**32, q) ** (2048 * 45)) < F(101, 100)


if __name__ == "__main__":
    level0()
    layout()
    checkwindows()
    orders()
    ranks()
