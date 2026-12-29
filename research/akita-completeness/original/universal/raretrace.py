import itertools
from fractions import Fraction as F
from functools import cache

from generaltrace import combined, early, genc, s, schur
from halfpair import images
from quarterpair import legacy

assert __debug__


def early_caps():
    grid = {
        i: value - early.opening(F(i, 10**8)) + F(3520 * 14336 * i, 10**8)
        for i, value in genc.grid(14).items()
    }
    caps = tuple(early.bounds(grid, k)[0] * 10**6 for k in range(1, 100)) + (
        F(230080000),
    )
    assert all(x <= y for x, y in itertools.pairwise(caps))
    return caps


@cache
def price(E, groups, weights):
    fixed = s * (1024 * 9632 + 4816 * (1904 + 240) + 224 * 192 + 56 * 496) - F("104.64")
    total = F(0)
    for lo, hi, wx, ux in [
        (0, 20, 58 if groups else 62, weights[0]),
        (20, 100, 58, weights[1]),
    ]:
        w, u = F(wx, 100), F(ux, 100)
        h = 1 - u - w
        assert h > 0 and (u > 0) == (groups > 0)
        z = combined(E, lo, hi, w, h, 1252000000)
        n = fixed + F(".01") + schur.opening(s) + w * legacy(w)
        if groups:
            n += u * (images(2 * s / u, groups) + 72)
        total += early.ex(n + z)
    return early.logup(total)


if __name__ == "__main__":
    assert 2**103 * early.ex(-18) ** 4 < 1
    E = early_caps()
    a = price(E, 0, (0, 0))
    for groups, weights, bound in [
        (7, (4, 3), 178),
        (13, (4, 4), 194),
        (17, (5, 4), 202),
        (23, (5, 5), 214),
        (37, (6, 6), 236),
    ]:
        b = price(E, groups, weights)
        print(groups, float(a), float(b), float((a + b) / 2))
        assert (a + b) / 2 <= F(bound, 10)
