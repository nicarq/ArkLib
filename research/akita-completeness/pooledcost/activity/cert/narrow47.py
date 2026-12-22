from common_report import compare
from concentrated import base, carry, surcharge_grid
from estimates import CENTRES, FULL, Request, integrate
from marginal_profiles import NARROW
from measure import bounded, boundpoly, moment_grid, sos, upperpoly
from observations import SPECIAL, WEIGHT, WIDE, grid, rr, target
from resources_bound import allowance_at


def core(cfg, p, lo, hi):
    fraction_source = 40 if cfg.excluded_openings else 47
    values = []
    for a in (target(1), target(2)):

        def table(o, a=a):
            baseline = moment_grid(FULL, cfg.excluded_openings, -63, a, p, o)[lo]
            return tuple(
                x + y
                for x, y in zip(baseline, surcharge_grid(fraction_source, a, p, o))
            )

        m = boundpoly(table(False), table(True))
        e, c = base(42, a, p)
        values.append(rr(min(upperpoly(sos(x), m, e, "main") for x in CENTRES)) + c)
    z = (
        min(values)
        + carry(p)
        + grid(6, p, "parity")
        + allowance_at(103, p, cfg.excluded_openings)[hi]
    )
    return WEIGHT * z**6 / (512 * 10**26)


if __name__ == "__main__":
    assert WIDE and not SPECIAL
    for om in ((), (65,), (109,)):
        assert all(bounded(64 + 2 * i, 1, om) >= 1 for i in range(16))
        cfg = Request(FULL, om, 63, 103, 5)
        compare(
            "thin47/" + str(sum(om)),
            [integrate(cfg, 30, limits=NARROW, method=core, verbose=True)],
        )
