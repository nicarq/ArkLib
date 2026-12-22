from functools import cache

from common_report import TIGHT, compare
from concentrated import charge_fixed
from estimates import CENTRES, FULL, OMIT_BOTH, Request, high_carry, integrate, tail
from measure import boundpoly, moment_grid, sos, upperpoly
from observations import SPECIAL, TAU, WEIGHT, WIDE, grid, pure, rr, target
from resources_bound import allowance_at


@cache
def common(cfg, p, lo):
    values = []
    for a in (target(1), target(2)):
        y, yo = (
            moment_grid(cfg.late_rows, cfg.excluded_openings, -cfg.low_bits, a, p, o)[
                lo
            ]
            for o in (False, True)
        )
        e = [0] + [
            rr(TAU / p, 2) * pure("main", j) + charge_fixed(44, a, j) / p
            for j in range(1, 7)
        ]
        m = boundpoly(y, yo)
        values.append(
            rr(min(upperpoly(sos(x), m, e, "main") for x in CENTRES))
            + tail(cfg.late_rows, cfg.low_bits, a, p)
        )
    return (
        min(values)
        + grid(6, p, "parity")
        + high_carry(cfg.late_rows, cfg.excluded_openings, cfg.low_bits, p)
    )


def second(cfg, p, lo, hi):
    z = (
        common(cfg, p, lo)
        + allowance_at(cfg.high_deficit, p, cfg.excluded_openings)[hi]
    )
    return WEIGHT * z**6 / (512 * 10**26)


if __name__ == "__main__":
    assert WIDE and not SPECIAL
    for absent in (False, True):
        cfg = Request(
            FULL[1:] if absent else FULL, OMIT_BOTH, 63, 44 - absent, 40 - absent
        )
        compare("normal47/" + str(absent), [integrate(cfg, 24, limits=TIGHT)])
    for absent in (False, True):
        cfg = Request(FULL[1:] if absent else FULL, OMIT_BOTH, 44, 104, 7)
        compare(
            "weak47/" + str(absent), [integrate(cfg, 24, limits=TIGHT, method=second)]
        )
