from math import comb

import combine
from law import F, Q, p, rr

assert __debug__


def fibers(rows, shells, price, draws, unknown, bits, gain, bound):
    bad = F(Q - 1, p - 1) * 9 ** (4 * (draws - 1)) / shells**rows
    assert bad < F(1, 2**gain)
    assert unknown < 2 ** ((bits - gain) * draws)
    assert 4096 * price * F(2, 2**gain) < F(1, 2**bound)
    print(
        "joint constant below 2^-",
        bound,
        "draws",
        draws,
        "loss per draw below 2^-",
        gain,
    )


def next_fifth():
    assert 3312 + 300 * 8 == 5712
    assert 6 * 128 * 32 == 192 * 128
    for i in (7, 8, 9, 10):
        assert 3312 <= i * 512 < (i + 1) * 512 <= 5712
    assert comb(128, 31) > 2**98
    fibers(4, 2**129, rr ** (128 * 300), 15, 2 ** (192 * 128), 4 * 4 * 127, 240, 226)


def terminal():
    assert 1108 + 96 * 7 == 1780
    assert 1780 + 4 * 32 == 7 * 256 + 64 + 52
    assert 1780 + 6 * 32 == 7 * 256 + 128 + 52
    assert combine.design(5) >= 52
    assert rr ** (96 * 128) < 2
    for i in (4, 5, 6):
        low = 256 * i + 128
        high = low + 64
        assert 1108 <= low < high <= 1780
        tops = {k + 6 - (k - 1108) % 7 for k in range(low, high)}
        assert len([k for k in tops if low < k < high]) == 9
        assert len([k for k in tops if k >= high]) <= 1
    price = rr ** (96 * 128) / F("0.7115") ** 3
    assert 4096 * price / 32 ** (4 * 51) < F(1, 2**174)
    fibers(
        3,
        comb(128, 31) * 2**31,
        price,
        9,
        2**8192 * F(5, 4) ** 384,
        4 * (5 * 63 - 3 * 9),
        189,
        174,
    )


if __name__ == "__main__":
    assert F(1, 2**174) < F(1, Q)
    next_fifth()
    terminal()
