from fractions import Fraction as F

from generaltrace import W, combined, early, ext, genc, s, schur

assert __debug__


def images(x, groups):
    if not x:
        return F(0)
    return F(1, 1000) + F(1904, groups) * (
        32 * ext.logup(ext.digit(groups * x))
        + 96 * ext.logup(ext.digit(2 * groups * x))
    )


def price(delta, groups, multiple):
    g = genc.grid(delta)
    E = tuple(early.bounds(g, k)[0] * 10**6 for k in range(1, 100)) + (F(230080000),)
    fixed = s * (1024 * 9632 + 4816 * (1904 + 240) + 224 * 192 + 56 * 496) - F("104.64")
    total = F(0)
    for lo, hi, x, y in ((0, 20, 62, 28), (20, 100, 58, 38)):
        w, h = F(x, 100), F(y, 100)
        u = 1 - w - h
        assert u > 0
        v = combined(E, lo, hi, w, h, 1252000000)
        n = (
            fixed
            + F(".01")
            + schur.opening(s)
            + w * W(w, int(delta > 5))
            + u * images(multiple * s / u, groups)
        )
        total += early.ex(n + v)
    return early.logup(total)


if __name__ == "__main__":
    assert 238 * 8 == 1904 and 62 * 8 == 496
    assert early.eta ** (238 * 128) * F(1000000002, 10**9) < F(1001, 1000)
    for d, limits in [
        (0, (1323, 1419, 1535)),
        (5, (1326, 1423, 1541)),
        (14, (1361, 1460, 1581)),
    ]:
        base = price(d, 7, 0)
        for N, limit in zip((7, 16, 23), limits, strict=True):
            other = price(d, N, 2)
            assert (base + other) / 2 <= F(limit, 100)
            print(
                "trace",
                d,
                N,
                float(base),
                float(other),
                float((base + other) / 2),
                flush=True,
            )
