from fractions import Fraction as F
from functools import cache
from math import ceil

from few_prices import coefficients
from groups import physical
from joint_price import terms
from paired_width import NATIVE
from price_windows import available, error
from three_profiles import MANDATORY
from window_prices import SHARE
from window_rank import OBSERVATIONS, projection

FLAT = F(3, 2)


@cache
def costs(block):
    out = []
    for k, profile in ((1, MANDATORY[0]), (2, MANDATORY[2 if block == 6 else 1])):
        n = NATIVE // k + OBSERVATIONS[block]
        length, h, _ = profile
        assert available(block, length) >= h
        v = error(profile)
        s, c, a, d = projection(profile, n, k, v, 84, 1, F(13, 21))
        print(block, k, n, length, h, s, c, ceil((a + d) * 2**80))
        out.append(a + d)
    return tuple(out)


def response(block):
    w = tuple(FLAT if 10 * block + i in (98, 99) else 1 for i in range(10))
    return terms(block, w, SHARE, costs(block), lambda i: coefficients(block, i))


@cache
def individual(block, share):
    j = physical(block).index(3)
    p = terms(
        block,
        tuple(int(i == j) for i in range(10)),
        share,
        costs(block),
        lambda i: coefficients(0, 3),
    )
    return tuple(x / 1000 for x in map(sum, zip(*p, strict=True)))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print("block, components, width, slots, masks, minor, projector, error at 2^-80")
    for b in OBSERVATIONS:
        print(
            "response in billionths",
            b,
            *(ceil(10**6 * x) for x in map(sum, zip(*response(b), strict=True))),
        )
