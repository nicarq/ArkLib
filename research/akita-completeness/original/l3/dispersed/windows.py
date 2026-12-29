import sys
from pathlib import Path

SRC = Path(__file__).resolve().parents[3] / "pooledcost"
sys.path[:0] = [
    str(SRC / x) for x in ["thirdloss", "pairgrid", "eightrows", "dependent"]
]
from fractions import Fraction as F
from functools import cache
from math import ceil

from third_spectrum import UNITS, Q, highest, spectrum
from window_rank import OBSERVATIONS, projection


@cache
def err(l, h, j):
    m = 4 * j
    short = spectrum(l, h, m - 1)
    full = spectrum(l, h, m)
    cost = F(2**32, Q) ** 2048 * (short + highest() ** m * full)
    return F(ceil(cost * UNITS), UNITS)


def risk(b, k, l, h, j):
    w = 3072 // k + OBSERVATIONS[b]
    v = err(l, h, j)
    s, c, a, d = projection((l, h, j), w, k, v, 84, 1, F(13, 21))
    return s, c, a + d
