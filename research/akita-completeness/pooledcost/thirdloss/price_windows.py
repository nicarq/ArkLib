from fractions import Fraction as F
from functools import cache
from math import ceil
from pathlib import Path

from band_charges import FLAT
from few_prices import coefficients
from groups import physical
from joint_price import terms
from live_labels import MISSING
from three_profiles import MANDATORY, UNITS
from window_prices import SHARE
from window_rank import OBSERVATIONS, projection, slots


def available(b, length):
    span = 12 - length
    starts = slots(b, length, 4 * span)
    selected = [starts[j] for j in range(min(starts), max(starts) + 1, span)]
    assert sum(map(len, selected)) == len(set.union(*selected))
    return 4 * span - MISSING // len(selected)


def error(profile):
    path = Path(__file__).with_name("third_spectrum.log")
    rows = [tuple(map(int, s.split())) for s in path.read_text().splitlines()]
    assert tuple(row[:3] for row in rows) == MANDATORY
    return F(rows[MANDATORY.index(profile)][4], UNITS)


@cache
def risks(b):
    out = []
    for k, profile in ((1, MANDATORY[0]), (2, MANDATORY[2 if b == 6 else 1])):
        width = 3072 // k + OBSERVATIONS[b]
        length, h, _ = profile
        available_rows = available(b, length)
        assert available_rows >= h
        v = error(profile)
        assert (2**4 + 4**4 + 8**4) * 21 == 13 * 84**2
        s, c, a, d = projection(profile, width, k, v, 84, 1, F(13, 21))
        print(
            "block, type, cap, slots, masks kept and available, minor, projection, bias in 2^-80",
            b,
            k,
            width,
            length,
            h,
            available_rows,
            s,
            c,
            ceil((a + d) * 2**80),
        )
        out.append(a + d)
    return tuple(out)


def response(b):
    weights = tuple(FLAT if 10 * b + i in (98, 99) else 1 for i in range(10))
    return terms(b, weights, SHARE, risks(b), lambda i: coefficients(b, i))


@cache
def individual(b, share):
    j = physical(b).index(3)
    terms_list = terms(
        b,
        tuple(int(i == j) for i in range(10)),
        share,
        risks(b),
        lambda i: coefficients(0, 3),
    )
    return tuple(x / 1000 for x in map(sum, zip(*terms_list, strict=True)))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for block in OBSERVATIONS:
        print(
            "response",
            block,
            *(ceil(10**6 * x) for x in map(sum, zip(*response(block), strict=True))),
        )
