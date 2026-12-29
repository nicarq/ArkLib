from fractions import Fraction as Q

import earlytrace as early
import extprice as ext
import schurtrace as schur
import sharpfull as sharp

assert __debug__


def images(s):
    return Q(1, 1000) + Q(1888, 18) * (
        32 * ext.logup(ext.digit(18 * s)) + 96 * ext.logup(ext.digit(36 * s))
    )


def price(t):
    p = Q(3, 32)
    r = Q(17, 20)
    u = sharp.revised(8 * t * r, 2, 128, p)
    v = sharp.revised(8 * t / r, 3, 128, p)
    x = sharp.revised(8 * t, 3, 128, p)
    y = sharp.revised(16 * t, 3, 64, p)
    a = Q(3 * (u + v) + 8 * x + 2 * y, 16000) + Q(11, 1000)
    print("W", t, u, v, x, y, float(a), flush=True)
    return a


def main():
    for P in [2, 4]:
        for r in range(P):
            assert {((r + P * j) * 8) % 11 for j in range(11)} == set(range(11))
        assert 16768 % P == 0
        assert 256 % P == 0
        for a in range(8):
            C = [i for i in range(65, 110) if i % 8 == a]
            assert len(C) == (6 if a in range(1, 6) else 5)
            assert len({i % 11 for i in C}) == len(C)
        assert 15808 + 128 * 109 == 29 * 1024 + 64
    assert early.eta ** (3 * 2048) < 1 + Q(2, 10000)
    assert sum(
        Q(m, 2**j)
        for m, j in [
            (1, 140),
            (1, 144),
            (1, 154),
            (4, 160),
            (1, 159),
            (1, 165),
            (1, 630),
            (1, 2045),
        ]
    ) < Q(1, 2**139)
    sharp.check_inputs()
    early.mask()
    early.initial()
    schur.images = images
    sharp.price = price
    g = {i: v + Q(".0002") for i, v in early.grid().items()}
    E = tuple(early.bounds(g, k)[0] * 10**6 for k in range(1, 101))
    result = sharp.fullprice(E, [(0, 20, 62, 28), (20, 100, 58, 38)])
    print("periodic", float(result), flush=True)
    assert result < Q("12.857")


if __name__ == "__main__":
    main()
