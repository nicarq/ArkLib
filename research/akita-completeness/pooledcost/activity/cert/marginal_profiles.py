from fractions import Fraction as F
from functools import cache

from common_report import TIGHT, compare
from estimates import CENTRES, FULL, Request, high_carry, integrate, tail
from measure import boundpoly, late, moment_grid, sos, upperpoly
from observations import SPECIAL, WEIGHT, grid, rr
from resources_bound import allowance_at
from smoothing import charged

HARMONICS = (F(-2611, 100), F(570, 100))
NARROW = (
    0,
    4,
    8,
    10,
    12,
    14,
    16,
    17,
    18,
    19,
    20,
    21,
    22,
    23,
    24,
    25,
    26,
    27,
    28,
    29,
    30,
    31,
    32,
    33,
    34,
    35,
    36,
    40,
    44,
    48,
    54,
    60,
    66,
)


@cache
def separate_pieces(cfg, p):
    rows, omits, b = cfg.late_rows, cfg.excluded_openings, cfg.low_bits
    assert rows == FULL and not omits and min(late(rows)) >= 5
    y, yo = [moment_grid(rows, omits, -b, HARMONICS, p, o) for o in (False, True)]
    extra = (
        tail(rows, b, HARMONICS, p)
        + grid(6, p, "parity")
        + high_carry(rows, omits, b, p)
    )
    return y, yo, extra, allowance_at(cfg.high_deficit, p, omits)


def marginal_cost(cfg, p, low, top):
    y, yo, extra, high = separate_pieces(cfg, p)
    err = charged(HARMONICS, p, y[low][6], "main")
    moments = boundpoly(y[low], yo[low])
    z = (
        rr(min(upperpoly(sos(c), moments, err, "main") for c in CENTRES))
        + extra
        + high[top]
    )
    return WEIGHT * z**6 / (512 * 10**26)


def main():
    assert not SPECIAL
    for h, b, mesh, limits in [
        (8, 44, 48, NARROW),
        (10, 63, 24, TIGHT),
        (12, 78, 24, TIGHT),
        (16, 85, 24, TIGHT),
    ]:
        cfg = Request(FULL, (), b, -h, -1)
        compare(
            "marginal" + str(h),
            [integrate(cfg, mesh, limits=limits, verbose=True, method=marginal_cost)],
        )
        separate_pieces.cache_clear()


if __name__ == "__main__":
    main()
