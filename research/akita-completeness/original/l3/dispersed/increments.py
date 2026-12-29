import os
import sys

from windows import SRC, F, cache, risk

os.environ["TARIFF"] = "prices.json"
ORDER = (
    "centered",
    "strips",
    "separate",
    "affine",
    "envelopes",
    "fewrows",
    "jointten",
    "eightrows",
    "population",
    "rotations",
    "bridge",
    "taper",
    "partials",
    "maskrank",
    "weighted",
    "freeprefix",
    "overlap",
)
sys.path.extend([str(SRC / x) for x in ORDER] + [str(SRC.parent / "selection")])
sys.path.extend(
    str(d)
    for d in sorted(SRC.iterdir())
    if d.is_dir() and d.name != "activity" and d.name not in ORDER
)
sys.modules.pop("colex", None)
sys.path[:0] = [str(SRC / x) for x in ORDER]
from few_prices import PLAN
from groups import physical
from hinge import earlier, whole_density
from joint_price import FIRST, SECOND, SQUARE, correction, parts, terms, tests
from offers import CELLS
from rowbounds import upper_root
from tariffs import mag, spec

__all__ = [
    "FIRST",
    "REF",
    "SECOND",
    "SHARE",
    "SQUARE",
    "SRC",
    "F",
    "S",
    "cache",
    "charge",
    "coefficients",
    "correction",
    "earlier",
    "mag",
    "parts",
    "physical",
    "risk",
    "spec",
    "terms",
    "tests",
    "upper_root",
    "whole_density",
]


def coefficients(b, i):
    return tuple(F(x, 100 * 1000 * 512 * CELLS[i]) for x in PLAN[b, i])


SHARE = F(3982, 10**6)
S = 10**9
REF = ((6, 17, 5), (10, 5, 1), (9, 8, 3))


@cache
def charge(b, profiles, single=0):
    r1, r2, r3 = profiles
    errors = risk(b, 1, *r1)[-1], risk(b, 2, *(r2 if b == 6 else r3))[-1]
    if single:
        weights = tuple(int(i == physical(b).index(3)) for i in range(10))
        share = SHARE * F(single, 10)
        fn = lambda i: coefficients(0, 3)
    else:
        weights = tuple(F(8, 5) if 10 * b + i in (98, 99) else 1 for i in range(10))
        share = SHARE
        fn = lambda i: coefficients(b, i)
    return tuple(sum(col) / 1000 for col in zip(*terms(b, weights, share, errors, fn)))
