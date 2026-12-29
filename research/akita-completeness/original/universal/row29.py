from fractions import Fraction as F

from complete import orders
from extraction import q
from free import one
from suffix import checkwindows, layout, window

assert __debug__


def blocked(c):
    return c % 64 < 6 or 12 <= c % 64 < 14


def verify():
    orders()
    layout()
    checkwindows()
    assert 2 * (768 * 8 - 511) - 32 * 9 > 10000
    assert 2 * (768 * 8 * 256 - 511) - 32 * 511 * 8 > 10000
    assert 2 * one(86, 65, 1533, 1) < F(1, 2**578)
    assert 29 * 1024 == 15808 + 108 * 128 + 64
    assert 96 == 16 * 6
    assert 128 * 96 == 1536 * 8
    assert q**1280 * 2**8000 < q**1536
    for t in [109, 108]:
        C = {c for c in window(t) if not blocked(c)}
        n = len(C)
        bands = {c // 64 for c in C}
        d = 2044 + len(bands) * 128
        print(t, n, d)
        if t == 109:
            assert 2 * ((n - 65) * 1024 - d) - 32 * 1024 > 1500
            assert 2 * ((n - 65) * 2048 - d) - 32 * 2048 > 1500
        else:
            for i in range(2048):
                assert (
                    sum((8 * (256 * t - 16768 + c) + i // 256) % 11 == 10 for c in C)
                    <= 21
                )
            cost = F()
            for r in range(1, 2049):
                rank = (n - 66) * r - (d * r // 128 if r < 64 else d)
                bits = max(2 * rank, (8 * rank - 2 * 21 * r) // 3) - 32 * (2 * r - 1)
                assert bits >= 200
                cost += F(4, 2 ** min(bits, 1000))
            assert 2 * cost < F(1, 2**196)
    n = len([c for c in range(80, 216) if c % 64 >= 6])
    assert n == 124
    cost = F()
    for r in range(1, 257):
        rank = 8 * (n - 110) * r
        if r < 64:
            rank -= (6139 + 384) * r // 128
        elif r < 128:
            rank -= 6139 * r // 256 + 384
        else:
            rank -= 6139 + 384
        if r < 256:
            bits = 4 * rank - 32 * (3 * r - 1)
        else:
            bits = 4 * rank - 32 * (2 * 511 - 1)
        assert bits >= 184
        cost += F(4, 2 ** min(1000, bits))
    assert 2 * cost < F(1, 2**180)
    assert F(2**32, q) ** (110 * 2048) < F(101, 100)
    assert F(1, 2**182) + F(2, 2**178) + F(2, 2**578) + F(1, 2**196) + F(1, 2**180) + F(
        1, 2**1500
    ) + F(1, 2**4000) < F(1, 2**176)
    print("marginal TV <2^-176")


if __name__ == "__main__":
    verify()
