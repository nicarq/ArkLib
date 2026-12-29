from fractions import Fraction as F
from functools import cache

from generaltrace import combined, early, ext, genc, s, schur
from sharpfull import revised

assert __debug__


@cache
def W(w):
    t = 1024 * s / (576 * w)
    p = F(1, 8)
    R = {58: F(83, 100), 62: F(79, 100)}[100 * w]

    def log(d, y):
        return revised(y, d, 576, p)

    return (
        F(9 * (log(2, t * R) + log(3, t / R)), 32000)
        + F(7 * revised(1024 * s / (448 * w), 3, 448, p), 16000)
        + F(".013")
    )


@cache
def images(x, groups):
    return F(1, 1000) + F(1904, groups) * (
        32 * ext.logup(ext.digit(groups * x))
        + 96 * ext.logup(ext.digit(2 * groups * x))
    )


@cache
def energy(delta):
    g = genc.grid(delta)
    return tuple(early.bounds(g, k)[0] * 10**6 for k in range(1, 100)) + (F(230080000),)


@cache
def price(delta, groups, Wprice=W):
    E = energy(delta)
    fixed = s * (1024 * 9632 + 4816 * (1904 + 240) + 224 * 192 + 56 * 496) - F("104.64")
    total = F(0)
    if groups:
        jobs = ((0, 20, 58, 28), (20, 100, 58, 38))
    else:
        jobs = ((0, 20, 62, 38), (20, 100, 58, 42))
    for lo, hi, x, y in jobs:
        w, h = F(x, 100), F(y, 100)
        u = 1 - w - h
        assert (u > 0 and groups) or u == groups == 0
        v = combined(E, lo, hi, w, h, 1252000000)
        n = (
            fixed
            + F(".01")
            + schur.opening(s)
            + w * Wprice(w)
            + (u * images(2 * s / u, groups) if u else 0)
        )
        total += early.ex(n + v)
    return early.logup(total)


def check():
    assert 238 * 8 == 1904 and 62 * 8 == 496
    assert early.eta ** (238 * 128) * F(1000000002, 10**9) < F(1001, 1000)
    assert early.eta ** (44 * 2048) * F("1.01") * early.ex(-F(".013")) < 1
    assert 32767 * 2 * (11 - 2) >= 6144 * 95 + 512
    assert 32767 * 2 * (22 - 2) >= 6144 * (95 + 43) + 512
    assert 32767 * 2 * (11 - 5) >= 6144 * 63 + 512
    assert 32767 * 2 * (22 - 5) >= 6144 * (63 + 43) + 512
    for j in range(1024):
        rows = {b for b in range(30) if 65 <= (1024 * b + j - 15808) // 128 < 109}
        assert rows == set(range(24, 29)) | (
            {29} if j < 64 else {23} if j >= 576 else set()
        )
    for x in (58, 62):
        w = F(x, 100)
        print("W", x, float(W(w)), flush=True)
    q = 2**32 - 99
    unit = sum(16**j for j in range(8))
    assert min(q // 2, 7 * unit) + 1 - q == -8 * unit + 99
    assert 7 * 64 + 49 == 497
    for d, targets in (
        (2, (1126, 1173, 1220, 1326, 1324)),
        (5, (1129, 1176, 1223, 1329, 1327)),
        (15, (1138, 1186, 1234, 1341, 1337)),
    ):
        v = price(d, 0)
        print("base", d, float(v), flush=True)
        for i, N in enumerate((7, 13, 17, 23)):
            z = price(d, N)
            correction = (224 * 497 - 4816 * 8) * s * 4
            assert (v + z) / 2 <= F(targets[i], 100)
            if N == 13:
                assert (v + z) / 2 + correction <= F(targets[4], 100)
            print(
                "pair",
                d,
                N,
                float(z),
                float((v + z) / 2),
                float((v + z) / 2 + correction),
                flush=True,
            )


if __name__ == "__main__":
    check()
