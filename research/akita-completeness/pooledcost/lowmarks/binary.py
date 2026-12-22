from fractions import Fraction as F
from math import comb

import counts as C
from counts import B
from extreme import parity


def rankdist():
    hist = {0: 1}
    for _ in range(16):
        out = {}
        for r, v in hist.items():
            out[r] = out.get(r, 0) + v * 2**r
            out[r + 1] = out.get(r + 1, 0) + v * (2**16 - 2**r)
        hist = out
    assert sum(hist.values()) == 2**256
    return hist


def pivot(r, sign=True):
    return min(
        F(1),
        sum(
            F(comb(128 - r, 31 - j), 2 ** (j if sign else 0))
            for j in range(min(31, r) + 1)
        )
        / B,
    )


def fzero():
    q = C.Q
    rho = F(2**32, q) ** 256
    p8, p16 = parity(8), parity(16)
    a = sum(n * max(pivot(r + 7), p16) for r, n in rankdist().items()) / 2**256
    b = p8 * F(1, 2**16) + F(1, 2**128)
    for r, n in rankdist().items():
        if 8 <= r <= 16:
            print(
                "r", r, "mass", float(F(n, 2**256)), "sign pivot", float(pivot(r + 7))
            )
    print("unstable/stable complement and exceptional", float(a), float(b))
    return rho * (a + b) + F(1, 2**12000)


if __name__ == "__main__":
    upper = fzero()
    assert upper < F(2161448, 10**9)
    print("chosen F0 cell binary", float(upper))
